import CliffordMarcusOliveira.Transfer
import Mathlib.Combinatorics.Hall.Finite

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n : Nat}

theorem row_mass (U : Sq n Complex) (h : Unitary U) (i : Fin n) :
    (univ.sum fun j => Complex.normSq (U i j)) = 1 := by
  apply Complex.ofReal_injective
  have e := congrArg (fun M : Sq n Complex => M i i) (show U * U.conjTranspose = 1 from h)
  simp only [mul_apply, one_apply_eq, conjTranspose_apply] at e
  rw [Complex.ofReal_sum, Complex.ofReal_one, <- e]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

theorem col_mass (U : Sq n Complex) (h : Unitary U) (j : Fin n) :
    (univ.sum fun i => Complex.normSq (U i j)) = 1 := by
  have g : Unitary U.conjTranspose := by
    rw [Unitary, conjTranspose_conjTranspose, h.other]
  simpa [Complex.star_def] using row_mass _ g j

theorem entry_bound (U : Sq n Complex) (h : Unitary U) (i j : Fin n) :
    Complex.normSq (U i j) <= 1 := by
  rw [<- row_mass _ h i]
  exact Finset.single_le_sum (f := fun t => Complex.normSq (U i t))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ j)

private theorem rectangle (w : Fin 5 -> Fin 5 -> Real) (hn : forall i j, 0 <= w i j)
    (hr : forall i, univ.sum (w i) = 1) (hc : forall j, (univ.sum fun i => w i j) = 1)
    (s t : Mask 5) (h : forall i, i IN s -> forall j, Not (j IN t) -> w i j < 1/9) :
    s.card <= t.card := by
  by_contra! g
  have sl : s.card <= 5 := by simpa using s.card_le_univ
  have tl : t.card <= 5 := by omega
  have cc : (compl t).card = 5 - t.card := by simp [Finset.card_compl]
  have sn : s.Nonempty := Finset.card_pos.mp (by omega)
  have tn : (compl t).Nonempty := Finset.card_pos.mp (by omega)
  have upper : (s.sum fun i => (compl t).sum (w i)) <
      s.sum (fun _ => (compl t).sum (fun _ => (1/9 : Real))) := by
    apply Finset.sum_lt_sum_of_nonempty sn
    intro i hi
    apply Finset.sum_lt_sum_of_nonempty tn
    intro j hj
    exact h i hi j (Finset.mem_compl.mp hj)
  have lower : (s.sum fun i => t.sum (w i)) <= t.card * (1 : Real) := by
    rw [Finset.sum_comm]
    have he : t.card * (1 : Real) = t.sum (fun _ => (1 : Real)) := by simp
    rw [he]
    apply Finset.sum_le_sum
    intro j _
    rw [<- hc j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hn _ _)
  have mass : (s.sum fun i => t.sum (w i)) + (s.sum fun i => (compl t).sum (w i)) = s.card := by
    rw [<- Finset.sum_add_distrib]
    simp [Finset.sum_add_sum_compl, hr]
  simp only [Finset.sum_const, nsmul_eq_mul, cc, Nat.cast_sub tl, Nat.cast_ofNat] at upper
  have sl' : (s.card : Real) <= 5 := by exact_mod_cast sl
  have gap : (t.card : Real) + 1 <= s.card := by exact_mod_cast g
  nlinarith [sq_nonneg ((s.card : Real) - 3),
    mul_nonneg (sub_nonneg.mpr sl') (sub_nonneg.mpr gap)]

/-- Hall matching on entries with squared modulus at least one ninth. -/
theorem heavy_matching (V : Sq 5 Complex) (h : Unitary V) :
    Exists fun p : Perm 5 => forall i, 1/9 <= Complex.normSq (V i (p i)) := by
  classical
  let t := fun i => univ.filter fun j => 1/9 <= Complex.normSq (V i j)
  have hall : forall s : Mask 5, s.card <= (s.biUnion t).card := by
    intro s
    apply rectangle (fun i j => Complex.normSq (V i j)) (fun _ _ => Complex.normSq_nonneg _)
      (row_mass V h) (col_mass V h)
    intro i hi j hj
    exact lt_of_not_ge fun a => hj (Finset.mem_biUnion.mpr
      (Exists.intro i (And.intro hi (Finset.mem_filter.mpr (And.intro (mem_univ _) a)))))
  cases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall with | intro p hp =>
  exact Exists.intro (Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp.1))
    (fun i => (Finset.mem_filter.mp (hp.2 i)).2)

end CliffordMarcusOliveira
