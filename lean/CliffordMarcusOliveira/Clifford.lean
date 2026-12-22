import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

scoped notation:50 x:51 " IN " y:51 => Membership.mem y x
scoped infixl:70 " .* " => HSMul.hSMul
scoped infixl:65 " :&: " => Inter.inter

abbrev Sq (n : Nat) (K : Type) := Matrix (Fin n) (Fin n) K
abbrev Mask (n : Nat) := Finset (Fin n)
abbrev Cl (n : Nat) := Matrix (Mask n) (Mask n) Real

variable {n k : Nat}

/-- Change one bit of the square-free word. -/
def toggle (i : Fin n) (s : Mask n) := symmDiff s {i}

theorem bit (i j : Fin n) (s : Mask n) :
    j IN toggle i s <-> if j = i then Not (j IN s) else j IN s := by
  by_cases h : j = i <;> simp [toggle, Finset.mem_symmDiff, h]

theorem toggle_twice (i : Fin n) (s : Mask n) : toggle i (toggle i s) = s := by
  ext t
  by_cases h : t = i <;> simp [bit, h]

theorem toggle_comm (i j : Fin n) (s : Mask n) :
    toggle i (toggle j s) = toggle j (toggle i s) := by
  ext t
  simp only [bit]
  split_ifs <;> simp

def phase (i : Fin n) (s : Mask n) : Real :=
  univ.prod (fun j => if j < i /\ j IN s then (-1 : Real) else 1)

theorem phase_toggle (i j : Fin n) (s : Mask n) :
    phase i (toggle j s) = (if j < i then -1 else 1) * phase i s := by
  let f (t : Fin n) : Real := if t = j then (if j < i then -1 else 1) else 1
  have h : univ.prod f = (if j < i then -1 else 1) := by simp [f]
  unfold phase
  rw [<- h, <- Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht : t = j
  . subst t
    by_cases h1 : j < i <;> by_cases h2 : j IN s <;> simp [bit, h1, h2]
  . simp [bit, ht]

theorem phase_sq (i : Fin n) (s : Mask n) : phase i s * phase i s = 1 := by
  unfold phase
  rw [<- Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro t _
  split <;> simp

/-- Left regular representation of the positive Clifford generators. -/
def gen (i : Fin n) : Cl n := of fun s t => if t = toggle i s then phase i s else 0

theorem gen_transpose (i : Fin n) : (gen i).transpose = gen i := by
  ext s t
  have h : s = toggle i t <-> t = toggle i s := by
    constructor <;> intro a <;> rw [a, toggle_twice]
  simp only [transpose_apply, gen, of_apply, h]
  by_cases g : t = toggle i s
  . subst t; simp [phase_toggle]
  . simp [g]

private theorem gen_mul (i j : Fin n) (s t : Mask n) :
    (gen i * gen j) s t =
      if t = toggle j (toggle i s) then
        phase i s * ((if i < j then -1 else 1) * phase j s) else 0 := by
  rw [mul_apply, Fintype.sum_eq_single (toggle i s)]
  . simp [gen, mul_ite, phase_toggle]
  . intro x hx; simp [gen, hx]

theorem gen_sq (i : Fin n) : gen i * gen i = 1 := by
  ext s t
  simp [gen_mul, toggle_twice, phase_sq, one_apply, eq_comm]

theorem gen_skew (i j : Fin n) (h : Ne i j) : gen i * gen j = -(gen j * gen i) := by
  ext s t
  rw [neg_apply, gen_mul, gen_mul, toggle_comm i j]
  rcases lt_or_gt_of_ne (show Ne i j from h) with hij | hij
  . simp [hij, not_lt.mpr hij.le, mul_comm]; split <;> simp
  . simp [hij, not_lt.mpr hij.le, mul_comm]; split <;> simp

def gamma (v : Fin n -> Real) : Cl n := univ.sum fun i => v i .* gen i

theorem gamma_transpose (v : Fin n -> Real) : (gamma v).transpose = gamma v := by
  simp [gamma, transpose_sum, gen_transpose]

theorem gamma_unit (i : Fin n) : gamma (Pi.single i 1) = gen i := by
  simp [gamma, Pi.single_apply, ite_smul]

theorem gamma_gen (v : Fin n -> Real) (j : Fin n) :
    gamma v * gen j + gen j * gamma v = (2 * v j) .* (1 : Cl n) := by
  unfold gamma
  rw [Matrix.sum_mul, Matrix.mul_sum, <- Finset.sum_add_distrib, Fintype.sum_eq_single j]
  . rw [Matrix.smul_mul, Matrix.mul_smul, gen_sq, two_mul, add_smul]
  . intro i hi
    rw [Matrix.smul_mul, Matrix.mul_smul, gen_skew i j hi, smul_neg, neg_add_cancel]

theorem gamma_rel (v w : Fin n -> Real) :
    gamma v * gamma w + gamma w * gamma v = (2 * dotProduct v w) .* (1 : Cl n) := by
  conv_lhs => arg 1; arg 2; unfold gamma
  conv_lhs => arg 2; arg 1; unfold gamma
  rw [Matrix.mul_sum, Matrix.sum_mul, <- Finset.sum_add_distrib]
  simp only [Matrix.mul_smul, Matrix.smul_mul, <- smul_add, gamma_gen, smul_smul,
    dotProduct, Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show w i * (2 * v i) = 2 * (v i * w i) by ring]

theorem gamma_sq (v : Fin n -> Real) (hv : dotProduct v v = 1) :
    gamma v * gamma v = 1 := by
  have h := gamma_rel v v
  rw [hv, mul_one, two_smul] at h
  ext i j
  have t := congrArg (fun m : Cl n => m i j) h
  simp only [Matrix.add_apply] at t
  linarith

end CliffordMarcusOliveira
