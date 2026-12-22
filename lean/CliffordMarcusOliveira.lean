import CliffordMarcusOliveira.Regular
import CliffordMarcusOliveira.Bound
import CliffordMarcusOliveira.Tao
import CliffordMarcusOliveira.Floor

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n : Nat}

theorem hits_iff_image (s : Slot n) (p : Perm n) :
    Hits s p <-> (bits s.row).image p = bits s.col := by
  constructor
  . intro h
    apply Finset.eq_of_subset_of_card_le
    . intro x hx
      simp only [bits, Finset.mem_image, mem_univ, true_and] at hx
      cases hx with | intro y hy =>
      cases hy.1 with | intro i hi =>
      rw [<- hy.2, <- hi]
      simpa [bits] using h i
    . simp only [bits, card_image_of_injective _ p.injective, card_image_of_injective _ s.hi,
        card_image_of_injective _ s.hj, le_refl]
  . intro h i
    have e : p (s.row i) IN bits s.col := by
      rw [<- h]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i))
    simpa [bits] using e

/-- The normalized trace of the Pin sandwich is the ordinary mask dot product. -/
theorem coordinate_minor (O : Sq n Real) (ho : Orth O) :
    Exists fun q : Cl n => Pin q /\
      dotProduct (coord q) (coord q) = 1 /\
      forall s : Slot n, dotProduct (coord q) (coord (B s q)) =
        O.det ^ s.size * (O.submatrix s.row s.col).det := by
  cases pin_lift O ho with | intro q h =>
  cases h with | intro hp hc =>
  refine Exists.intro q (And.intro hp (And.intro ?_ ?_))
  . rw [<- trace_coordinates hp.mem hp.mem, ip_pin hp]
  . intro s
    rw [<- trace_coordinates hp.mem (B_mem s hp.mem), minor_identity O ho q hp hc]

theorem T6_maximum :
    IsGreatest {x : Real | Exists fun U => Unitary U /\ T6 U = x} (5/4) := by
  constructor
  . exact Exists.intro tao (And.intro tao_unitary tao_T6)
  . intro x hx
    cases hx with | intro U he =>
    rw [<- he.2]
    exact T6_bound U he.1

end CliffordMarcusOliveira
