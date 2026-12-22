import CliffordMarcusOliveira.Patterns

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

private def d (x : Real) : Complex := Complex.mk (1 - 4*x) 0
private def a (x y : Real) : Complex := Complex.mk x y
private def b (x y : Real) : Complex := Complex.mk x (-y)

def kernel5 (x y : Real) : Fin 5 -> Complex := ![d x, a x y, b x y, b x y, a x y]
def paley (x y : Real) : Sq 5 Complex := of fun i j => kernel5 x y (i-j)

private theorem correlation (x y : Real) (h : 5*x^2 + y^2 - 2*x = 0) (t : Fin 5) :
    (univ.sum fun i => kernel5 x y i * star (kernel5 x y (t+i))) =
      if t = 0 then 1 else 0 := by
  rw [Fin.sum_univ_five]
  fin_cases t
  . change d x * star (d x) + a x y * star (a x y) + b x y * star (b x y) + b x y * star (b x y) + a x y * star (a x y) = 1
    apply Complex.ext <;> simp [d,a,b] <;> first | ring1 | linear_combination 4 * h
  . change d x * star (a x y) + a x y * star (b x y) + b x y * star (b x y) + b x y * star (a x y) + a x y * star (d x) = 0
    apply Complex.ext <;> simp [d,a,b] <;> first | ring1 | linear_combination -h
  . change d x * star (b x y) + a x y * star (b x y) + b x y * star (a x y) + b x y * star (d x) + a x y * star (a x y) = 0
    apply Complex.ext <;> simp [d,a,b] <;> first | ring1 | linear_combination -h
  . change d x * star (b x y) + a x y * star (a x y) + b x y * star (d x) + b x y * star (a x y) + a x y * star (b x y) = 0
    apply Complex.ext <;> simp [d,a,b] <;> first | ring1 | linear_combination -h
  . change d x * star (a x y) + a x y * star (d x) + b x y * star (a x y) + b x y * star (b x y) + a x y * star (b x y) = 0
    apply Complex.ext <;> simp [d,a,b] <;> first | ring1 | linear_combination -h

theorem paley_unitary (x y : Real) (h : 5*x^2 + y^2 - 2*x = 0) :
    Unitary (paley x y) := by
  unfold Unitary
  ext i j : 2
  rw [mul_apply, <- Equiv.sum_comp (Equiv.subLeft i), one_apply]
  have e : forall k : Fin 5, j - (i-k) = j-i+k := by intro k; abel
  simp only [conjTranspose_apply, paley, of_apply, Equiv.subLeft_apply,
    sub_sub_cancel, e, correlation x y h, sub_eq_zero, eq_comm]

theorem paley_minor (x y : Real) (i : Fin 5) :
    m (paley x y) (cycle5 i) = 16 * x^2 * y^2 := by
  have e1 : (i+4)-(i+3) = 1 := by revert i; decide +kernel
  have e2 : (i+1)-(i+2) = 4 := by revert i; decide +kernel
  have e3 : (i+4)-(i+2) = 2 := by revert i; decide +kernel
  have e4 : (i+1)-(i+3) = 3 := by revert i; decide +kernel
  change Complex.normSq ((paley x y).submatrix (left5 i) (right5 i)).det = _
  rw [det_fin_two]
  simp only [submatrix_apply, left5, right5, paley, of_apply, cons_val_zero,
    cons_val_one, e1, e2, e3, e4]
  change Complex.normSq (a x y * a x y - b x y * b x y) = _
  simp [Complex.normSq_apply, a, b]
  ring

def curve (r : Real) := paley (2/(5+r^2)) (r * (2/(5+r^2)))

theorem curve_unitary (r : Real) : Unitary (curve r) := by
  apply paley_unitary
  have h : 0 < 5 + r^2 := by positivity
  field_simp
  ring

theorem curve_value (r : Real) : W (curve r) = 1280*r^2/(5+r^2)^4 := by
  simp only [W, curve, paley_minor, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h : 0 < 5 + r^2 := by positivity
  field_simp
  ring

def witness := curve (Real.sqrt (5/3))

theorem witness_unitary : Unitary witness := curve_unitary _

theorem witness_value : W witness = 27/25 := by
  rw [witness, curve_value, Real.sq_sqrt (by norm_num)]
  norm_num

end CliffordMarcusOliveira
