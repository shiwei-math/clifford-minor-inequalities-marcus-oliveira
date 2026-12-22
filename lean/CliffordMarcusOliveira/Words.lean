import CliffordMarcusOliveira.Clifford

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n k l : Nat}

def bits (a : Fin k -> Fin n) : Mask n := univ.image a

def rest (a : Fin (k+1) -> Fin n) : Fin k -> Fin n := fun i => a i.succ

theorem rest_inj {a : Fin (k+1) -> Fin n} (h : Function.Injective a) :
    Function.Injective (rest a) := h.comp (Fin.succ_injective _)

theorem bits_step (a : Fin (k+1) -> Fin n) :
    bits a = insert (a 0) (bits (rest a)) := by
  ext t
  simp [bits, rest, Fin.exists_fin_succ, eq_comm]

theorem head_new {a : Fin (k+1) -> Fin n} (h : Function.Injective a) :
    Not (a 0 IN bits (rest a)) := by
  simp [bits, rest, h.eq_iff]

def word : {k : Nat} -> (Fin k -> Fin n) -> Cl n
| 0, _ => 1
| _+1, a => gen (a 0) * word (rest a)

theorem word_orth (a : Fin k -> Fin n) : word a * (word a).transpose = 1 := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word, transpose_mul, gen_transpose, Matrix.mul_assoc,
      <- Matrix.mul_assoc (word _), ih, Matrix.one_mul, gen_sq]

private theorem gen_word (i : Fin n) (a : Fin k -> Fin n) (h : Function.Injective a) :
    gen i * word a = ((-1 : Real)^k * (if i IN bits a then -1 else 1)) .*
      (word a * gen i) := by
  induction k with
  | zero => simp [bits, word]
  | succ k ih =>
    rw [word, bits_step, <- Matrix.mul_assoc, Matrix.mul_assoc _ (word _), pow_succ]
    by_cases g : i = a 0
    . subst i
      rw [Matrix.mul_assoc,
        ih _ (rest_inj h), Matrix.mul_smul]
      simp [head_new h]
    . rw [gen_skew _ _ g, neg_mul, Matrix.mul_assoc, ih _ (rest_inj h), Matrix.mul_smul]
      by_cases p : i IN bits (rest a) <;> simp [g, p]

theorem gen_word_disjoint (i : Fin n) (a : Fin k -> Fin n) (h : Function.Injective a)
    (g : Not (i IN bits a)) :
    gen i * word a = (-1 : Real)^k .* (word a * gen i) := by
  simpa [g] using gen_word i a h

private theorem inter_step (a : Fin (k+1) -> Fin n) (h : Function.Injective a) (s : Mask n) :
    (bits a :&: s).card = (bits (rest a) :&: s).card + if a 0 IN s then 1 else 0 := by
  rw [bits_step]
  by_cases g : a 0 IN s
  . rw [Finset.insert_inter_of_mem g, Finset.card_insert_of_notMem (by simp [head_new h])]
    simp [g]
  . simp [Finset.insert_inter_of_notMem g, g]

theorem word_cross (a : Fin k -> Fin n) (b : Fin l -> Fin n)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    word a * word b = ((-1 : Real)^(k*l) * (-1 : Real)^(bits a :&: bits b).card) .*
      (word b * word a) := by
  induction k with
  | zero => simp [bits, word]
  | succ k ih =>
    rw [word, Matrix.mul_assoc, ih _ (rest_inj ha), Matrix.mul_smul,
      <- Matrix.mul_assoc, gen_word _ b hb, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc, inter_step a ha, Nat.succ_mul, pow_add, pow_add]
    split <;> simp only [pow_zero, pow_one] <;> congr 1 <;> ring

def revSign : Nat -> Real
| 0 => 1
| k+1 => revSign k * (-1)^k

theorem word_reverse (a : Fin k -> Fin n) (h : Function.Injective a) :
    (word a).transpose = revSign k .* word a := by
  induction k with
  | zero => simp [word, revSign]
  | succ k ih =>
    rw [word, transpose_mul, gen_transpose, ih _ (rest_inj h), Matrix.smul_mul,
        gen_word_disjoint _ _ (rest_inj h) (head_new h), smul_smul, revSign]
    rw [mul_assoc, <- pow_add, <- two_mul, pow_mul]
    norm_num

/-- Ordered injective listings: minor orientation follows the chosen listings. -/
structure Slot (n : Nat) where
  size : Nat
  row : Fin size -> Fin n
  col : Fin size -> Fin n
  hi : Function.Injective row
  hj : Function.Injective col

def overlap (a b : Slot n) : Nat :=
  (bits a.row :&: bits b.row).card + (bits a.col :&: bits b.col).card

def B (a : Slot n) (x : Cl n) := word a.row * x * (word a.col).transpose

theorem B_adjoint_eq (a : Slot n) (x : Cl n) :
    (word a.row).transpose * x * word a.col = B a x := by
  simp only [B, word_reverse _ a.hi, word_reverse _ a.hj, Matrix.smul_mul, Matrix.mul_smul]

theorem B_involution (a : Slot n) (x : Cl n) : B a (B a x) = x := by
  rw [B, <- B_adjoint_eq, <- Matrix.mul_assoc, <- Matrix.mul_assoc, word_orth,
    Matrix.one_mul, Matrix.mul_assoc, word_orth, Matrix.mul_one]

theorem B_skew (a b : Slot n) (h : Odd (overlap a b)) (x : Cl n) :
    B a (B b x) = -(B b (B a x)) := by
  have rearr (s t : Slot n) : B s (B t x) =
      (word s.row * word t.row) * x * (word s.col * word t.col).transpose := by
    simp only [B, transpose_mul, Matrix.mul_assoc]
  rw [rearr, rearr b, word_cross _ _ a.hi b.hi, word_cross _ _ a.hj b.hj,
    transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hp : (-1 : Real)^(overlap a b) = -1 := h.neg_one_pow
  rw [overlap, pow_add] at hp
  rw [mul_mul_mul_comm, hp, <- pow_add, <- two_mul, pow_mul]
  norm_num

end CliffordMarcusOliveira
