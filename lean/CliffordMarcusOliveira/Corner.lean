import CliffordMarcusOliveira.Padding

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

abbrev corner (V : Sq 5 Complex) : Sq 6 Complex := pad (by decide) V
abbrev up (i : Fin 5) : Fin 6 := Fin.castLE (by decide) i

theorem corner_in (V : Sq 5 Complex) (i j : Fin 5) : corner V (up i) (up j) = V i j :=
  pad_in _ _ _ _

theorem corner_row (V : Sq 5 Complex) (i : Fin 5) : corner V 5 (up i) = 0 := by
  rw [corner, pad_left _ _ _ _ (by decide)]
  have h : Not ((5 : Fin 6) = up i) := by revert i; decide +kernel
  simp [h]

theorem corner_col (V : Sq 5 Complex) (i : Fin 5) : corner V (up i) 5 = 0 := by
  rw [corner, pad_right _ _ _ _ (by decide)]
  have h : Not (up i = (5 : Fin 6)) := by revert i; decide +kernel
  simp [h]

theorem corner_last (V : Sq 5 Complex) : corner V 5 5 = 1 := by
  rw [corner, pad_right _ _ _ _ (by decide)]
  simp

private def plus (a : Fin 2 -> Fin 5) : Fin 3 -> Fin 6 := ![up (a 0), up (a 1), 5]

private theorem first_half (V : Sq 5 Complex) (i : Fin 5) :
    m (corner V) (triple (Fin.castAdd 5 i)) = m V (cycle5 i) := by
  have er : tauRow (Fin.castAdd 5 i) = plus (left5 i) := by
    funext j; revert i j; decide +kernel
  have ec : tauCol (Fin.castAdd 5 i) = plus (right5 i) := by
    funext j; revert i j; decide +kernel
  change Complex.normSq ((corner V).submatrix (tauRow (Fin.castAdd 5 i))
    (tauCol (Fin.castAdd 5 i))).det =
    Complex.normSq (V.submatrix (left5 i) (right5 i)).det
  rw [er, ec, det_fin_three, det_fin_two]
  simp [plus, corner_in, corner_row, corner_col, corner_last]

private theorem second_half (V : Sq 5 Complex) (i : Fin 5) :
    m (corner V) (triple (Fin.natAdd 5 i)) = 0 := by
  have er : tauRow (Fin.natAdd 5 i) 2 = 5 := by revert i; decide +kernel
  have ec : forall j, Exists fun a => tauCol (Fin.natAdd 5 i) j = up a := by
    revert i; decide +kernel
  change Complex.normSq ((corner V).submatrix (tauRow (Fin.natAdd 5 i))
    (tauCol (Fin.natAdd 5 i))).det = _
  rw [det_eq_zero_of_row_eq_zero 2]
  . simp
  . intro j
    cases ec j with | intro a ha =>
    rw [submatrix_apply, er, ha, corner_row]

theorem T6_corner (V : Sq 5 Complex) : T6 (corner V) = W V := by
  unfold T6
  rw [Fin.sum_univ_add (a := 5) (b := 5)]
  simp only [first_half, second_half, Finset.sum_const_zero, add_zero, W]

end CliffordMarcusOliveira
