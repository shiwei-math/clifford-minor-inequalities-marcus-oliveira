import CliffordMarcusOliveira.Words

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n k : Nat}

abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
def Unitary (U : Sq n Complex) : Prop := U * U.conjTranspose = 1

theorem Unitary.other {U : Sq n Complex} (h : Unitary U) : U.conjTranspose * U = 1 :=
  mul_eq_one_comm.mp h

def m (U : Sq n Complex) (s : Slot n) : Real :=
  Complex.normSq (U.submatrix s.row s.col).det

def Hits (s : Slot n) (p : Fin n -> Fin n) : Prop :=
  forall i, Exists fun j => s.col j = p (s.row i)

instance hitsDec (s : Slot n) (p : Fin n -> Fin n) : Decidable (Hits s p) := by
  unfold Hits
  infer_instance

def incidence (s : Slot n) (p : Fin n -> Fin n) : Nat := if Hits s p then 1 else 0

private theorem det_support (E : Sq n Complex) (a : Fin k -> Fin n)
    (ha : Function.Injective a) (he : forall i, Not (i IN Set.range a) ->
      forall j, E i j = (1 : Sq n Complex) i j) :
    E.det = (E.submatrix a a).det := by
  let P : Matrix (Fin n) (Fin k) Complex := of fun i j => if i = a j then 1 else 0
  let Q : Matrix (Fin k) (Fin n) Complex := of fun i j => (E - 1) (a i) j
  have hPQ : 1 + P * Q = E := by
    ext i j
    rw [Matrix.add_apply, mul_apply]
    by_cases g : i IN Set.range a
    . cases g with | intro r hr =>
      subst i
      simp [P, Q, ha.eq_iff, ite_mul]
    . have hg : forall t, Not (i = a t) := fun t h => g (Exists.intro t h.symm)
      simp [P, hg, he i g]
  have hQP : 1 + Q * P = E.submatrix a a := by
    ext i j
    simp [P, Q, mul_apply, mul_ite, one_apply, ha.eq_iff]
  exact (congrArg det hPQ.symm).trans ((det_one_add_mul_comm P Q).trans (congrArg det hQP))

def maskRows (U : Sq n Complex) (s : Slot n) : Sq n Complex :=
  of fun i j => if (Exists fun r => s.row r = i) then
    (if (Exists fun t => s.col t = j) then U i j else 0) else U i j

/-- Mask, multiply by the adjoint, and compress to the affected rows. -/
theorem mask_det (U : Sq n Complex) (h : Unitary U) (s : Slot n) :
    (maskRows U s).det * star U.det = (m U s : Complex) := by
  have he : forall i, Not (i IN Set.range s.row) -> forall j,
      (maskRows U s * U.conjTranspose) i j = (1 : Sq n Complex) i j := by
    intro i hi j
    change Not (Exists fun t => s.row t = i) at hi
    rw [<- show U * U.conjTranspose = 1 from h]
    simp [mul_apply, maskRows, hi]
  have gram : (maskRows U s * U.conjTranspose).submatrix s.row s.row =
      (U.submatrix s.row s.col) * (U.submatrix s.row s.col).conjTranspose := by
    ext i j
    rw [submatrix_apply, mul_apply, mul_apply]
    symm
    apply Fintype.sum_of_injective s.col s.hj
    . intro t ht
      change Not (Exists fun r => s.col r = t) at ht
      simp [maskRows, ht]
    . intro t
      simp [maskRows]
  rw [<- det_conjTranspose, <- det_mul, det_support _ _ s.hi he, gram, det_mul,
    det_conjTranspose, m, Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

def leib (U : Sq n Complex) (p : Perm n) : Complex :=
  (((Equiv.Perm.sign p : Int) : Complex)) * univ.prod (fun i => U i (p i))

theorem leib_sum (U : Sq n Complex) : univ.sum (leib U) = U.det := by
  rw [<- det_transpose, det_apply']
  rfl

def weight (U : Sq n Complex) (p : Perm n) : Real := (leib U p * star U.det).re

theorem weight_mass (U : Sq n Complex) (h : Unitary U) : univ.sum (weight U) = 1 := by
  have hd : U.det * star U.det = 1 := by
    rw [<- det_conjTranspose, <- det_mul, show U * U.conjTranspose = 1 from h, det_one]
  unfold weight
  rw [<- Complex.re_sum, <- Finset.sum_mul, leib_sum, hd, Complex.one_re]

private theorem mask_leib (U : Sq n Complex) (s : Slot n) (p : Perm n) :
    leib (maskRows U s) p = if Hits s p then leib U p else 0 := by
  by_cases h : Hits s p
  . simp only [h, ite_true, leib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : Exists fun r => s.row r = i
    . cases hi with | intro r hr =>
      subst i
      simp [maskRows, h r]
    . simp [maskRows, hi]
  . simp only [h, ite_false, leib]
    unfold Hits at h
    cases not_forall.mp h with | intro i hi =>
    rw [Finset.prod_eq_zero (mem_univ (s.row i)) (by simp [maskRows, hi]), mul_zero]

/-- A single real signed table, simultaneously valid for every minor. -/
theorem signed_transfer (U : Sq n Complex) (h : Unitary U) (s : Slot n) :
    m U s = univ.sum fun p : Perm n => weight U p * (incidence s p : Real) := by
  have e := congrArg Complex.re (mask_det U h s)
  rw [Complex.ofReal_re, <- leib_sum (maskRows U s), Finset.sum_mul, Complex.re_sum] at e
  rw [<- e]
  apply Finset.sum_congr rfl
  intro p _
  rw [mask_leib]
  by_cases g : Hits s p <;> simp [g, weight, incidence]

end CliffordMarcusOliveira
