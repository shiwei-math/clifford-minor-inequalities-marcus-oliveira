import CliffordMarcusOliveira.Corner

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

def PathOK (p : Perm 5) : Prop :=
  (Exists fun i => p i = i) \/ (Exists fun i =>
    zeroSpec (min (up i) (up (p i))) (max (up i) (up (p i)))
      (min (up (p i)) (up (p (p i)))) (max (up (p i)) (up (p (p i)))))

instance (p : Perm 5) : Decidable (PathOK p) := by unfold PathOK; infer_instance

open Equiv.Perm in
private theorem path_cases : forall (a : Fin 5) (b : Fin 4) (c : Fin 3) (d : Fin 2),
    PathOK (decomposeFin'Symm a (decomposeFin'Symm b
      (decomposeFin'Symm c (decomposeFin'Symm d 1)))) := by
  decide +kernel

private theorem unroll {n : Nat} (p : Perm (n+2)) :
    Exists fun a => Exists fun q => p = Equiv.Perm.decomposeFin'Symm a q := by
  have e := Equiv.Perm.decomposeFin'.symm_apply_apply p
  exact Exists.intro _ (Exists.intro _ e.symm)

theorem path_ok (p : Perm 5) : PathOK p := by
  cases unroll (n := 3) p with | intro a ha =>
  cases ha with | intro q hq =>
  cases unroll (n := 2) q with | intro b hb =>
  cases hb with | intro r hr =>
  cases unroll (n := 1) r with | intro c hc =>
  cases hc with | intro s hs =>
  cases unroll (n := 0) s with | intro d hd =>
  cases hd with | intro t ht =>
  have g : t = 1 := Equiv.ext (fun i => Fin.ext (by omega))
  rw [hq, hr, hs, ht, g]
  exact path_cases _ _ _ _

def rect (U : Sq 6 Complex) (i j a b : Fin 6) :=
  Complex.normSq (U i a * U j b - U i b * U j a)

private theorem rect_swap (U : Sq 6 Complex) (i j a b : Fin 6) :
    rect U (min i j) (max i j) (min a b) (max a b) = rect U i j a b := by
  have neg (x y : Complex) : Complex.normSq (x-y) = Complex.normSq (y-x) := by
    rw [<- neg_sub, Complex.normSq_neg]
  unfold rect
  rcases le_total i j with h | h <;> rcases le_total a b with g | g
  . rw [min_eq_left h, max_eq_right h, min_eq_left g, max_eq_right g]
  . rw [min_eq_left h, max_eq_right h, min_eq_right g, max_eq_left g, neg]
  . rw [min_eq_right h, max_eq_left h, min_eq_left g, max_eq_right g,
      mul_comm (U j a), mul_comm (U j b), neg]
  . rw [min_eq_right h, max_eq_left h, min_eq_right g, max_eq_left g,
      mul_comm (U j b), mul_comm (U j a)]

theorem listed_rect (U : Sq 6 Complex) (t : Fin 45) :
    m U (zeroSlot t) = rect U (zeroRow t 0) (zeroRow t 1) (zeroCol t 0) (zeroCol t 1) := by
  change Complex.normSq (U.submatrix (zeroRow t) (zeroCol t)).det = _
  rw [det_fin_two]
  rfl

theorem diagonal_slot (V : Sq 5 Complex) (i : Fin 5) :
    Exists fun t => zeroRow t 1 = 5 /\
      m (corner V) (zeroSlot t) = Complex.normSq (V i i) := by
  have hz : zeroSpec (up i) 5 (up i) 5 := by revert i; decide +kernel
  cases (zero_list_exact _ _ _ _).mp hz with | intro t ht =>
  refine Exists.intro t (And.intro ht.2.1 ?_)
  rw [listed_rect, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, rect, corner_in, corner_col, corner_last]
  simp

theorem path_slot (V : Sq 5 Complex) (i j k : Fin 5)
    (h : zeroSpec (min (up i) (up j)) (max (up i) (up j))
      (min (up j) (up k)) (max (up j) (up k))) :
    Exists fun t => zeroRow t 1 < 5 /\ m (corner V) (zeroSlot t) =
      Complex.normSq (V i j * V j k - V i k * V j j) := by
  cases (zero_list_exact _ _ _ _).mp h with | intro t ht =>
  refine Exists.intro t (And.intro ?_ ?_)
  . rw [ht.2.1]
    exact max_lt (by exact i.isLt) (by exact j.isLt)
  . rw [listed_rect, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, rect_swap, rect,
      corner_in, corner_in, corner_in, corner_in]

end CliffordMarcusOliveira
