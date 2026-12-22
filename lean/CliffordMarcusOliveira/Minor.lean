import CliffordMarcusOliveira.Words
import CliffordMarcusOliveira.Pin

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n k : Nat}

local infixr:90 " <o> " => Function.comp

def omitAt (b : Fin (k+1) -> Fin n) (j : Fin (k+1)) := b <o> j.succAbove

private theorem omit_succ (b : Fin (k+2) -> Fin n) (j : Fin (k+1)) :
    word (omitAt b j.succ) = gen (b 0) * word (omitAt (rest b) j) := by
  rw [word]
  have e : rest (omitAt b j.succ) = omitAt (rest b) j := by
    ext i; simp [rest, omitAt, Fin.succ_succAbove_succ]
  rw [e]
  simp [omitAt]

private theorem omit_zero (b : Fin (k+1) -> Fin n) :
    omitAt b 0 = rest b := by
  ext i; simp [rest, omitAt]

/-- Contraction of a Clifford word. No grade or dimension restriction. -/
theorem contract (v : Fin n -> Real) (b : Fin (k+1) -> Fin n) :
    (word b).transpose * gamma v =
      (univ.sum fun j => (2 * ((-1 : Real)^j.val * v (b j))) .*
        (word (b <o> j.succAbove)).transpose) +
      (-1 : Real)^(k+1) .* (gamma v * (word b).transpose) := by
  induction k with
  | zero =>
    simp [word, gen_transpose]
    exact eq_sub_of_add_eq' (gamma_gen _ _)
  | succ k ih =>
    rw [word, transpose_mul, gen_transpose, Matrix.mul_assoc,
      show gen (b 0) * gamma v = (2 * v (b 0)) .* (1 : Cl n) - gamma v * gen (b 0)
        from eq_sub_of_add_eq' (gamma_gen _ _),
      mul_sub, Matrix.mul_smul, Matrix.mul_one, <- Matrix.mul_assoc, ih, add_mul,
      Matrix.sum_mul]
    conv_rhs => rw [Fin.sum_univ_succ]
    have ez : b <o> (0 : Fin (k+2)).succAbove = rest b := omit_zero _
    rw [ez, pow_succ _ (k+1)]
    have es :
        (univ.sum fun j : Fin (k+1) => (2 * ((-1 : Real)^j.succ.val * v (b j.succ))) .*
          (word (b <o> j.succ.succAbove)).transpose) =
        -(univ.sum fun j : Fin (k+1) => ((2 * ((-1 : Real)^j.val * v (rest b j))) .*
          (word (rest b <o> j.succAbove)).transpose) * gen (b 0)) := by
      rw [<- Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [show word (b <o> j.succ.succAbove) =
        gen (b 0) * word (rest b <o> j.succAbove) from omit_succ _ _, transpose_mul,
        gen_transpose, Matrix.smul_mul, Fin.val_succ, pow_succ]
      simp [rest]
    rw [es, Matrix.smul_mul, Matrix.mul_assoc (gamma v)]
    simp only [Fin.val_zero, pow_zero, one_mul, mul_neg_one, neg_smul]
    abel

def amplitude (q A C : Cl n) : Real := (A * q * C * q.transpose).trace

private theorem amp_pull (q A C : Cl n) (i : Fin n) (v : Fin n -> Real)
    (hv : gen i * q = q * gamma v) :
    amplitude q (gen i * A) C = amplitude q A (C * gamma v) := by
  have ht := congrArg Matrix.transpose hv
  simp only [transpose_mul, gen_transpose, gamma_transpose] at ht
  unfold amplitude
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (gen i), Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ht]

private theorem amp_contract (q : Cl n) (a b : Fin (k+1) -> Fin n)
    (ha : Function.Injective a) (v : Fin n -> Real) (hv : gen (a 0) * q = q * gamma v) :
    amplitude q (word a) (word b).transpose =
      univ.sum fun j => (-1 : Real)^j.val * v (b j) *
        amplitude q (word (rest a)) (word (omitAt b j)).transpose := by
  let A := word (rest a)
  let C := (word b).transpose
  have back : (-1 : Real)^(k+1) * amplitude q A (gamma v * C) =
      -amplitude q (word a) C := by
    have ha' : A * gen (a 0) = (-1 : Real)^k .* word a := by
      rw [word, gen_word_disjoint _ _ (rest_inj ha) (head_new ha), smul_smul,
        <- pow_add, <- two_mul, pow_mul]
      simp [A]
    unfold amplitude
    rw [<- Matrix.mul_assoc _ (gamma v), Matrix.mul_assoc A, <- hv,
      <- Matrix.mul_assoc, ha', Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      trace_smul, smul_eq_mul, <- mul_assoc, <- pow_add,
      show k+1+k = 2*k+1 by omega, pow_succ, pow_mul]
    norm_num
  have e := amp_pull q A C (a 0) v hv
  change amplitude q (word a) C = amplitude q A ((word b).transpose * gamma v) at e
  rw [contract] at e
  have es (D : Cl n) (f : Fin (k+1) -> Cl n) (r : Real) :
      amplitude q A (univ.sum f + r .* D) =
        (univ.sum fun i => amplitude q A (f i)) + r * amplitude q A D := by
    simp [amplitude, mul_add, add_mul, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  rw [es, back] at e
  have sc (r : Real) (D : Cl n) : amplitude q A (r .* D) = r * amplitude q A D := by
    simp [amplitude]
  simp only [sc, mul_assoc (2 : Real), <- Finset.mul_sum] at e
  change amplitude q (word a) C =
    univ.sum fun j => (-1 : Real)^j.val * v (b j) * amplitude q A (word (omitAt b j)).transpose
  unfold omitAt
  linarith

def ip (x y : Cl n) := (y * x.transpose).trace / (Fintype.card (Mask n) : Real)

private theorem amp_det (O : Sq n Real) (ho : Orth O) (q : Cl n) (hp : Pin q)
    (hc : Covers q O) (a b : Fin k -> Fin n) (ha : Function.Injective a) :
    amplitude q (word a) (word b).transpose =
      (Fintype.card (Mask n) : Real) * O.det^k * (O.submatrix a b).det := by
  induction k with
  | zero => simp [word, amplitude, hp.ortho]
  | succ k ih =>
    have hv : gen (a 0) * q = q * gamma (O.det .* O (a 0)) := by
      rw [hc.row ho]
      simp [gamma, Finset.smul_sum, Matrix.mul_sum, smul_smul]
    rw [amp_contract q a b ha _ hv, det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih _ _ (rest_inj ha), submatrix_submatrix, submatrix_apply, Pi.smul_apply, smul_eq_mul,
      pow_succ]
    unfold omitAt rest
    simp only [Function.comp_def]
    ring

theorem minor_identity (O : Sq n Real) (ho : Orth O) (q : Cl n) (hp : Pin q)
    (hc : Covers q O) (s : Slot n) :
    ip q (B s q) = O.det ^ s.size * (O.submatrix s.row s.col).det := by
  have hd : Ne (Fintype.card (Mask n) : Real) 0 := by positivity
  change amplitude q (word s.row) (word s.col).transpose / _ = _
  rw [amp_det O ho q hp hc _ _ s.hi]
  field_simp

end CliffordMarcusOliveira
