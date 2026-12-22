import CliffordMarcusOliveira.Bessel
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Choose

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n : Nat}

/-- The Clifford algebra is the generated subalgebra, not the ambient matrix ring. -/
def regular (n : Nat) : Subalgebra Real (Cl n) :=
  Algebra.adjoin Real (Set.range gen)

theorem gen_mem (i : Fin n) : gen i IN regular n := Algebra.subset_adjoin (Set.mem_range_self i)

theorem gamma_mem (v : Fin n -> Real) : gamma v IN regular n :=
  (regular n).sum_mem fun i _ => (regular n).smul_mem (gen_mem i) _

theorem Pin.mem {q : Cl n} (h : Pin q) : q IN regular n := by
  induction h with
  | unit => exact (regular n).one_mem
  | step u _ _ ih => exact (regular n).mul_mem (gamma_mem u) ih

theorem word_mem {k : Nat} (a : Fin k -> Fin n) : word a IN regular n := by
  induction k with
  | zero => exact (regular n).one_mem
  | succ k ih => exact (regular n).mul_mem (gen_mem (a 0)) (ih (rest a))

theorem B_mem (s : Slot n) {x : Cl n} (hx : x IN regular n) : B s x IN regular n := by
  rw [B, word_reverse _ s.hj]
  exact (regular n).mul_mem ((regular n).mul_mem (word_mem _) hx)
    ((regular n).smul_mem (word_mem _) _)

private def backSign (i : Fin n) (s : Mask n) : Real :=
  univ.prod (fun j => if i < j /\ j IN s then (-1 : Real) else 1)

private theorem backSign_toggle (i j : Fin n) (s : Mask n) :
    backSign i (toggle j s) = (if i < j then -1 else 1) * backSign i s := by
  let f (t : Fin n) : Real := if t = j then (if i < j then -1 else 1) else 1
  have h : univ.prod f = (if i < j then -1 else 1) := by simp [f]
  unfold backSign
  rw [<- h, <- Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht : t = j
  . subst t
    by_cases h1 : i < j <;> by_cases h2 : j IN s <;> simp [bit, h1, h2]
  . simp [bit, ht]

private theorem backSign_sq (i : Fin n) (s : Mask n) : backSign i s * backSign i s = 1 := by
  unfold backSign
  rw [<- Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro t _
  split <;> simp

private def rightGen (i : Fin n) : Cl n :=
  of fun s t => if t = toggle i s then backSign i s else 0

private theorem right_sym (i : Fin n) : (rightGen i).transpose = rightGen i := by
  ext s t
  have h : s = toggle i t <-> t = toggle i s := by
    constructor <;> intro a <;> rw [a, toggle_twice]
  simp only [transpose_apply, rightGen, of_apply, h]
  by_cases g : t = toggle i s
  . subst t; simp [backSign_toggle]
  . simp [g]

private theorem right_comm (i j : Fin n) : rightGen i * gen j = gen j * rightGen i := by
  ext s t
  rw [mul_apply, mul_apply, Fintype.sum_eq_single (toggle i s)]
  . symm
    rw [Fintype.sum_eq_single (toggle j s)]
    . simp [gen, rightGen, phase_toggle, backSign_toggle, toggle_comm i j,
        mul_ite, mul_comm]
    . intro x hx; simp [gen, hx]
  . intro x hx; simp [rightGen, hx]

private theorem commutes {x : Cl n} (hx : x IN regular n) (i : Fin n) :
    rightGen i * x = x * rightGen i := by
  have e : regular n <= Subalgebra.centralizer Real (Set.singleton (rightGen i)) := by
    apply Algebra.adjoin_le
    intro a ha
    cases ha with | intro j hj =>
    rw [<- hj]
    apply (Subalgebra.mem_centralizer_iff Real).mpr
    intro b hb
    rw [Set.mem_singleton_iff.mp hb, right_comm]
  exact ((Subalgebra.mem_centralizer_iff Real).mp (e hx)) _ (Set.mem_singleton _)

private theorem flip_insert (s : Mask n) (i : Fin n) (h : Not (i IN s)) :
    toggle i s = insert i s := by
  ext t
  by_cases e : t = i <;> simp [e, bit, h]

private theorem constant_diag {x : Cl n}
    (hx : forall i, rightGen i * x = x * rightGen i) (s : Mask n) : x s s = x {} {} := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    have e := congrArg (fun m : Cl n => m s (toggle i s)) (hx i)
    have hr : forall t, rightGen i t (toggle i s) =
        if t = s then backSign i s else 0 := by
      intro t
      rw [<- right_sym, transpose_apply]
      simp [rightGen, toggle_twice, backSign_toggle]
    simp only [mul_apply, hr, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true] at e
    rw [Fintype.sum_eq_single (toggle i s)] at e
    . have hz : Ne (backSign i s) 0 := left_ne_zero_of_mul_eq_one (backSign_sq i s)
      simp only [rightGen, of_apply, ite_true, flip_insert s i hi] at e
      exact (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hz (e.trans (mul_comm _ _))).trans ih
    . intro t ht; simp [rightGen, ht]

/-- The vacuum column gives the coefficients of the bitmask basis. -/
def coord (x : Cl n) (s : Mask n) := x s {}

private theorem col_dot {x y : Cl n} (hx : x IN regular n) (hy : y IN regular n) (s : Mask n) :
    (x.transpose * y) s s = dotProduct (coord x) (coord y) := by
  apply constant_diag
  intro i
  have e := congrArg Matrix.transpose (commutes hx i)
  rw [transpose_mul, transpose_mul, right_sym] at e
  rw [<- Matrix.mul_assoc, <- e, Matrix.mul_assoc, commutes hy, Matrix.mul_assoc]

theorem trace_coordinates {x y : Cl n} (hx : x IN regular n) (hy : y IN regular n) :
    ip x y = dotProduct (coord x) (coord y) := by
  rw [ip, trace_mul_comm]
  simp only [trace, diag_apply, col_dot hx hy, Finset.sum_const, card_univ, nsmul_eq_mul]
  have h : Ne (Fintype.card (Mask n) : Real) 0 := by positivity
  field_simp


private theorem unit_coord (s : Mask n) :
    Exists fun x : Cl n => x IN regular n /\ coord x = Pi.single s 1 := by
  induction s using Finset.induction_on with
  | empty =>
    exact Exists.intro 1 (And.intro (regular n).one_mem
      (by funext i; simp [coord, one_apply, Pi.single_apply]))
  | @insert i s hi ih =>
    cases ih with | intro x hx =>
    refine Exists.intro (phase i s .* (gen i * x)) (And.intro
      ((regular n).smul_mem ((regular n).mul_mem (gen_mem i) hx.1) _) ?_)
    funext t
    have eq : toggle i t = s <-> t = insert i s := by
      rw [<- flip_insert _ _ hi]
      constructor
      . intro a; rw [<- a, toggle_twice]
      . intro a; rw [a, toggle_twice]
    have e : x (toggle i t) {} = if t = insert i s then 1 else 0 := by
      change coord x (toggle i t) = _
      simp only [hx.2, Pi.single_apply, eq]
    rw [coord, Matrix.smul_apply, mul_apply, Fintype.sum_eq_single (toggle i t)]
    . rw [e, Pi.single_apply]
      by_cases g : t = insert i s
      . rw [g, <- flip_insert _ _ hi]
        simp [gen, phase_toggle, phase_sq]
      . simp [g]
    . intro j hj; simp [gen, hj]

theorem coord_bijective : Function.Bijective (fun x : regular n => coord (x : Cl n)) := by
  constructor
  . intro x y h
    apply Subtype.ext
    let z : Cl n := x.val - y.val
    have hz : z IN regular n := (regular n).sub_mem x.property y.property
    have hc : coord z = 0 := by
      funext s
      exact sub_eq_zero.mpr (congrFun h s)
    ext i j
    have e : dotProduct (z.col j) (z.col j) = 0 := by
      change (z.transpose * z) j j = 0
      rw [col_dot hz hz, hc, zero_dotProduct]
    exact sub_eq_zero.mp (congrFun (dotProduct_self_eq_zero.mp e) i)
  . intro v
    choose f hf using unit_coord (n := n)
    have he : (univ.sum fun i => v i .* f i) IN regular n :=
      (regular n).sum_mem fun i _ => (regular n).smul_mem (hf i).1 _
    refine Exists.intro (Subtype.mk _ he) ?_
    funext j
    have aux (i : Mask n) : f i j {} = if j = i then 1 else 0 := by
      change coord (f i) j = _
      rw [(hf i).2, Pi.single_apply]
    simp [coord, Matrix.sum_apply, aux, mul_ite]

theorem mask_count (n : Nat) : Fintype.card (Mask n) = 2 ^ n := by simp [Mask]

end CliffordMarcusOliveira
