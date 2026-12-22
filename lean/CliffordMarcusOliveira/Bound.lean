import CliffordMarcusOliveira.Path
import CliffordMarcusOliveira.Matching
import CliffordMarcusOliveira.Identity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

private theorem two_costs (a b c d : Complex) (ha : 1/9 <= Complex.normSq a)
    (hb : 1/9 <= Complex.normSq b) (hc : Complex.normSq c <= 1) :
    1/162 <= Complex.normSq d + Complex.normSq (a*b-c*d) := by
  have u : 1/81 <= Complex.normSq (a*b) := by
    rw [Complex.normSq_mul]
    have e := mul_le_mul ha hb (by norm_num) (Complex.normSq_nonneg _)
    linarith
  have v : Complex.normSq (c*d) <= Complex.normSq d := by
    rw [Complex.normSq_mul]
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hc
  have id (x y : Complex) :
      2 * (Complex.normSq y + Complex.normSq (x-y)) =
        Complex.normSq x + Complex.normSq (x-2*y) := by
    simp [Complex.normSq_apply]
    ring
  linarith [id (a*b) (c*d), Complex.normSq_nonneg (a*b-2*(c*d))]

theorem corner_gap (V : Sq 5 Complex) (h : Unitary V) : 1/162 <= F (corner V) := by
  cases heavy_matching V h with | intro p hp =>
  have hn (t : Fin 45) : 0 <= m (corner V) (zeroSlot t) := Complex.normSq_nonneg _
  rcases path_ok p with fix | path
  . cases fix with | intro i hi =>
    cases diagonal_slot V i with | intro t ht =>
    have e := hp i
    rw [hi] at e
    apply le_trans _ (Finset.single_le_sum (f := fun r => m (corner V) (zeroSlot r))
      (fun r _ => hn r) (mem_univ t))
    rw [ht.2]
    linarith
  . cases path with | intro i hi =>
    cases diagonal_slot V (p i) with | intro t ht =>
    cases path_slot V i (p i) (p (p i)) hi with | intro u hu =>
    have ne : Ne t u := by
      intro g
      have lt := hu.1
      rw [<- g, ht.1] at lt
      exact (lt_irrefl _ lt)
    have e := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun r => m (corner V) (zeroSlot r)) (Finset.subset_univ ({t,u} : Finset _))
      (fun r _ _ => hn r)
    rw [Finset.sum_pair ne, ht.2, hu.2] at e
    exact (two_costs _ _ _ _ (hp i) (hp (p i)) (entry_bound V h i (p (p i)))).trans e

theorem W_upper (V : Sq 5 Complex) (h : Unitary V) : W V <= 5/4 - 1/648 := by
  have e := tao_identity (corner V) (pad_unitary _ _ h)
  rw [T6_corner] at e
  linarith [corner_gap V h]

private theorem compact_unitary :
    IsCompact {V : Sq 5 Complex | Unitary V} := by
  have big : IsCompact ((Metric.closedBall (0 : Complex) 1).matrix : Set (Sq 5 Complex)) :=
    (isCompact_closedBall _ _).matrix
  apply big.of_isClosed_subset
  . exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
      continuous_const
  . intro V h
    rw [Set.mem_matrix]
    intro i j
    have e := entry_bound V h i j
    rw [Complex.normSq_eq_norm_sq] at e
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith

theorem W_maximum : Exists fun V : Sq 5 Complex => Unitary V /\
    (forall U, Unitary U -> W U <= W V) /\ 27/25 <= W V /\ W V <= 5/4 - 1/648 := by
  have cont : Continuous W := by
    unfold W
    apply continuous_finsetSum
    intro i _
    exact Complex.continuous_normSq.comp
      (continuous_id.matrix_submatrix (cycle5 i).row (cycle5 i).col).matrix_det
  cases compact_unitary.exists_isMaxOn (Exists.intro witness witness_unitary) cont.continuousOn
    with | intro V hv =>
  refine Exists.intro V (And.intro hv.1 (And.intro (fun U h => hv.2 h) (And.intro ?_ ?_)))
  . rw [<- witness_value]
    exact hv.2 witness_unitary
  . exact W_upper V hv.1

end CliffordMarcusOliveira
