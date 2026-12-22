import CliffordMarcusOliveira.Clifford

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n : Nat}

def Orth (O : Sq n Real) : Prop := O.transpose * O = 1

theorem Orth.other {O : Sq n Real} (h : Orth O) : O * O.transpose = 1 :=
  mul_eq_one_comm.mp h

theorem Orth.det_sq {O : Sq n Real} (h : Orth O) : O.det ^ 2 = 1 := by
  have g := congrArg det h.other
  rwa [det_mul, det_transpose, <- pow_two, det_one] at g

private theorem isom {O : Sq n Real} (h : Orth O) (x y : Fin n -> Real) :
    dotProduct (O.mulVec x) (O.mulVec y) = dotProduct x y := by
  rw [<- dotProduct_transpose_mulVec, mulVec_mulVec, show O.transpose * O = 1 from h, one_mulVec, dotProduct_comm]

def house (u : Fin n -> Real) : Sq n Real := 1 - (2 : Real) .* vecMulVec u u

theorem house_act (u v : Fin n -> Real) :
    (house u).mulVec v = v - (2 * dotProduct u v) .* u := by
  rw [house, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp [mul_assoc, mul_comm]

theorem house_sq (u : Fin n -> Real) (hu : dotProduct u u = 1) :
    house u * house u = 1 := by
  simp only [house, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, vecMulVec_mul_vecMulVec, hu, one_smul]
  module

theorem house_det (u : Fin n -> Real) (hu : dotProduct u u = 1) :
    (house u).det = -1 := by
  have e : house u = 1 + replicateCol Unit ((-2 : Real) .* u) * replicateRow Unit u := by
    ext i j
    simp [house, mul_apply, vecMulVec_apply, sub_eq_add_neg, mul_assoc]
  rw [e, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hu]
  norm_num

private theorem gamma_lin (v w : Fin n -> Real) (t : Real) :
    gamma (v - t .* w) = gamma v - t .* gamma w := by
  simp [gamma, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]

theorem reflect_gamma (u v : Fin n -> Real) (hu : dotProduct u u = 1) :
    gamma ((house u).mulVec v) * gamma u = (house u).det .* (gamma u * gamma v) := by
  rw [house_act, gamma_lin, house_det _ hu, sub_mul, Matrix.smul_mul, gamma_sq _ hu]
  have a := gamma_rel u v
  rw [<- a]
  module

/-- Pin words in the concrete left regular representation. -/
inductive Pin : Cl n -> Prop
| unit : Pin 1
| step (u : Fin n -> Real) (hu : dotProduct u u = 1) {q : Cl n} (hq : Pin q) :
    Pin (gamma u * q)

theorem Pin.ortho {q : Cl n} (h : Pin q) : q * q.transpose = 1 := by
  induction h with
  | unit => simp
  | step u hu h ih =>
    rw [transpose_mul, gamma_transpose, Matrix.mul_assoc, <- Matrix.mul_assoc _ _ (gamma u),
      ih, Matrix.one_mul, gamma_sq _ hu]

def Covers (q : Cl n) (O : Sq n Real) : Prop :=
  forall v, gamma (O.mulVec v) * q = O.det .* (q * gamma v)

private theorem lift_step (O : Sq n Real) (u : Fin n -> Real)
    (hu : dotProduct u u = 1) {q : Cl n} (h : Covers q O) :
    Covers (gamma u * q) (house u * O) := by
  intro v
  rw [<- mulVec_mulVec, <- Matrix.mul_assoc, reflect_gamma _ _ hu, Matrix.smul_mul,
    Matrix.mul_assoc, h, Matrix.mul_smul, smul_smul, det_mul, Matrix.mul_assoc]

private theorem align (x y : Fin n -> Real) (hx : dotProduct x x = 1)
    (hy : dotProduct y y = 1) (h : Ne x y) :
    Exists fun u : Fin n -> Real => dotProduct u u = 1 /\ (house u).mulVec x = y /\
      forall z, dotProduct x z = dotProduct y z -> (house u).mulVec z = z := by
  let d := x - y
  let r := Real.sqrt (dotProduct d d)
  have hp : 0 < dotProduct d d := by
    have hn : Ne d 0 := sub_ne_zero.mpr h
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (d i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
  have hr : Ne r 0 := (Real.sqrt_ne_zero').mpr hp
  have hr2 : r ^ 2 = dotProduct d d := Real.sq_sqrt hp.le
  refine Exists.intro ((Inv.inv r) .* d) (And.intro ?_ (And.intro ?_ ?_))
  . rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, <- hr2]
    field_simp
  . have hd : 2 * dotProduct d x = dotProduct d d := by
      unfold d
      rw [sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, hx, hy, dotProduct_comm x y]
      ring
    rw [house_act, smul_dotProduct, smul_eq_mul, smul_smul,
      show 2 * ((Inv.inv r) * dotProduct d x) * (Inv.inv r) = 1 by field_simp; linarith, one_smul]
    exact sub_sub_cancel _ _
  . intro z hz
    rw [house_act, smul_dotProduct, show dotProduct d z = 0 by
          rw [show d = x - y from rfl, sub_dotProduct, hz, sub_self]]
    simp

private theorem lift_aux (s : Mask n) (O : Sq n Real) (h : Orth O)
    (fixed : forall i, Not (i IN s) -> O.mulVec (Pi.single i 1) = Pi.single i 1) :
    Exists fun q => Pin q /\ Covers q O := by
  induction s using Finset.induction_on generalizing O with
  | empty =>
    have he : O = 1 := Matrix.ext_of_mulVec_single fun i => by rw [one_mulVec, fixed i (by simp)]
    rw [he]
    exact Exists.intro 1 (And.intro Pin.unit (by intro; simp))
  | @insert i s hi ih =>
    let y : Fin n -> Real := Pi.single i 1
    let x := O.mulVec y
    by_cases he : x = y
    . apply ih _ h
      intro j hj
      by_cases g : j = i
      . subst j; exact he
      . exact fixed j (by simp [g, hj])
    have hy : dotProduct y y = 1 := by simp [y]
    obtain hex := align x y ((isom h y y).trans hy) hy he
    cases hex with | intro u hs =>
    cases hs with | intro hu hs =>
    cases hs with | intro hxy hfix =>
    have hh : Orth (house u * O) := by
      have ht : (house u).transpose = house u := by simp [house, transpose_vecMulVec]
      rw [Orth, transpose_mul, ht, Matrix.mul_assoc, <- Matrix.mul_assoc (house u),
          house_sq _ hu, Matrix.one_mul]
      exact h
    have hf : forall j, Not (j IN s) ->
        (house u * O).mulVec (Pi.single j 1) = Pi.single j 1 := by
      intro j hj
      rw [<- mulVec_mulVec]
      by_cases g : j = i
      . subst j; exact hxy
      have hj' := fixed j (by simp [g, hj])
      rw [hj']
      exact hfix _ (by simpa only [hj'] using isom h y (Pi.single j 1))
    cases ih _ hh hf with | intro q hs =>
    cases hs with | intro hq hc =>
    have hc' := lift_step _ u hu hc
    rw [<- Matrix.mul_assoc, house_sq _ hu, Matrix.one_mul] at hc'
    exact Exists.intro _ (And.intro (Pin.step u hu hq) hc')

theorem pin_lift (O : Sq n Real) (h : Orth O) : Exists fun q => Pin q /\ Covers q O :=
  lift_aux univ O h (by simp)

theorem Covers.row {O : Sq n Real} {q : Cl n} (h : Covers q O) (ho : Orth O)
    (i : Fin n) : gen i * q = O.det .* (q * gamma (O i)) := by
  have a := h (O.transpose.mulVec (Pi.single i 1))
  rw [mulVec_mulVec, ho.other, one_mulVec, gamma_unit, mulVec_single_one] at a
  exact a

end CliffordMarcusOliveira
