import CliffordMarcusOliveira.Curve
import Mathlib.Analysis.Convex.Hull

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n k : Nat}

def reSlot (e : Fin k -> Fin n) (he : Function.Injective e) (s : Slot k) : Slot n :=
  Slot.mk s.size (fun i => e (s.row i)) (fun i => e (s.col i))
    (he.comp s.hi) (he.comp s.hj)

private theorem overlap_re (e : Fin k -> Fin n) (he : Function.Injective e) (s t : Slot k) :
    overlap (reSlot e he s) (reSlot e he t) = overlap s t := by
  have bits_re {l : Nat} (a : Fin l -> Fin k) :
      bits (fun i => e (a i)) = (bits a).image e := by simp [bits, image_image, Function.comp_def]
  simp only [overlap, reSlot, bits_re, <- Finset.image_inter _ _ he,
    Finset.card_image_of_injective _ he]

def liftedCycle (h : 5 <= n) (i : Fin 5) : Slot n :=
  reSlot (Fin.castLE h) (Fin.castLE_injective h) (cycle5 i)

theorem W_embedded (h : 5 <= n) (O : Sq n Real) (ho : Orth O) :
    (univ.sum fun i => rMinor O (liftedCycle h i)) <= 1 := by
  apply odd_minor _ _ O ho
  intro i j hij
  rw [liftedCycle, liftedCycle, overlap_re, cycle_odd _ _ hij]
  decide

def incl (h : k <= n) : Matrix (Fin n) (Fin k) Complex :=
  of fun i j => if i = Fin.castLE h j then 1 else 0

private theorem incl_iso (h : k <= n) : (incl h).conjTranspose * incl h = 1 := by
  ext i j : 2
  simp [incl, mul_apply, one_apply, (Fin.castLE_injective h).eq_iff, eq_comm]

/-- Block sum with the identity, without a change of ambient index type. -/
def pad (h : k <= n) (V : Sq k Complex) : Sq n Complex :=
  1 + incl h * (V-1) * (incl h).conjTranspose

theorem pad_unitary (h : k <= n) (V : Sq k Complex) (hv : Unitary V) :
    Unitary (pad h V) := by
  let P := incl h
  have cancel : (V-1) + (V.conjTranspose-1) + (V-1) * (V.conjTranspose-1) = 0 := by
    simp only [sub_mul, mul_sub, show V * V.conjTranspose = 1 from hv, Matrix.one_mul, Matrix.mul_one]
    abel
  have eq : pad h V * (pad h V).conjTranspose =
      1 + P * ((V-1) + (V.conjTranspose-1) + (V-1) * (V.conjTranspose-1)) * P.conjTranspose := by
    unfold pad
    dsimp [P]
    simp only [conjTranspose_add, conjTranspose_one, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, show forall A : Matrix (Fin k) (Fin n) Complex,
        (incl h).conjTranspose * (incl h * A) = A by
          intro A; rw [<- Matrix.mul_assoc, incl_iso, Matrix.one_mul]]
    abel
  rw [Unitary, eq, cancel, Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem pad_in (h : k <= n) (V : Sq k Complex) (i j : Fin k) :
    pad h V (Fin.castLE h i) (Fin.castLE h j) = V i j := by
  simp [pad, incl, mul_apply, one_apply, (Fin.castLE_injective h).eq_iff, ite_mul, mul_ite, eq_comm]

theorem pad_right (h : k <= n) (V : Sq k Complex) (i j : Fin n) (g : k <= j.val) :
    pad h V i j = if i = j then 1 else 0 := by
  have hn : forall t : Fin k, Not (j = Fin.castLE h t) := by
    intro t a; subst j; exact (not_le.mpr t.isLt) g
  simp [pad, incl, mul_apply, one_apply, hn]

theorem pad_left (h : k <= n) (V : Sq k Complex) (i j : Fin n) (g : k <= i.val) :
    pad h V i j = if i = j then 1 else 0 := by
  have hn : forall t : Fin k, Not (i = Fin.castLE h t) := by
    intro t a; subst i; exact (not_le.mpr t.isLt) g
  simp [pad, incl, mul_apply, one_apply, hn]

theorem pad_minor (h : k <= n) (V : Sq k Complex) (s : Slot k) :
    m (pad h V) (reSlot (Fin.castLE h) (Fin.castLE_injective h) s) = m V s := by
  have e : (pad h V).submatrix (fun i => Fin.castLE h (s.row i))
      (fun i => Fin.castLE h (s.col i)) = V.submatrix s.row s.col := by
    ext i j : 2; exact pad_in _ _ _ _
  unfold m reSlot
  rw [e]

def realData (n : Nat) : Set (Slot n -> Real) :=
  {x | Exists fun O : Sq n Real => Orth O /\ rMinor O = x}

private theorem separate (s : Fin 5 -> Slot n) (V : Sq n Complex)
    (hr : forall O, Orth O -> (univ.sum fun i => rMinor O (s i)) <= 1)
    (hv : 1 < (univ.sum fun i => m V (s i))) :
    Not (m V IN convexHull Real (realData n)) := by
  let C := {x : Slot n -> Real | (univ.sum fun i => x (s i)) <= 1}
  have hc : Convex Real C := by
    intro x hx y hy a b ha hb hab
    change (univ.sum fun i => a * x (s i) + b * y (s i)) <= 1
    rw [Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans
      (by rw [mul_one, mul_one, hab])
  intro h
  apply not_le_of_gt hv
  apply (convexHull_min (s := realData n) _ hc) h
  intro x hx
  cases hx with | intro O ho =>
  rw [<- ho.2]
  exact hr O ho.1

theorem witness_outside : Not (m witness IN convexHull Real (realData 5)) :=
  separate cycle5 witness W_real (by change 1 < W witness; rw [witness_value]; norm_num)

theorem eriksson_61 (h : 5 <= n) :
    Unitary (pad h witness) /\
    Not (m (pad h witness) IN convexHull Real (realData n)) := by
  refine And.intro (pad_unitary h _ witness_unitary) (separate (liftedCycle h) _ (W_embedded h) ?_)
  simp only [liftedCycle, pad_minor]
  change 1 < W witness
  rw [witness_value]
  norm_num

end CliffordMarcusOliveira
