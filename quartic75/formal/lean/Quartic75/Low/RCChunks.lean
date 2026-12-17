import Quartic75.Low.RCRead

/-! # Joining individually checked decimal strings -/
namespace EllipseRef.Input
open Quartic75.Data (decimal)
set_option autoImplicit false

private lemma places_add (a b : List String) : places (a++b) = places a + places b := by
  induction a with
  | nil => simp [places]
  | cons s a ih => simp only [List.cons_append,places,ih,add_assoc]

private lemma read_add (n : ℕ) (a b : List String) : read n (a++b) = read (read n a) b := by
  induction a generalizing n with
  | nil => rfl
  | cons s a ih => rw [List.cons_append,read,ih,read]

private lemma read_shift (n : ℕ) (b : List String) :
    read n b = n*10^(places b) + read 0 b := by
  induction b generalizing n with
  | nil => simp [read,places]
  | cons s b ih =>
    rw [read,read,places,pow_add,ih (n*_+_),ih (0*_+_)]
    ring

/-- Use the text only in the per-chunk checks. Arithmetic on larger
    groups of chunks operates on pairs of nonnegative integers. -/
structure Chunk where
  text : List String
  value : ℕ
  digits : ℕ
  val_ok : read 0 text = value
  digits_ok : places text = digits

def Chunk.join (a b : Chunk) : Chunk where
  text := a.text++b.text
  value := a.value * 10^b.digits + b.value
  digits := a.digits+b.digits
  val_ok := by rw [read_add,read_shift,a.val_ok,b.val_ok,b.digits_ok]
  digits_ok := by rw [places_add,a.digits_ok,b.digits_ok]

theorem exact_join {n : ℕ} (w : Chunk) {N D : ℤ}
    (hn : ((n*10^w.digits+w.value:ℕ):ℤ) = N) (hd : (10:ℤ)^(30+w.digits) = D) :
    (decimal n w.text:ℝ) = (N:ℝ) / D := by
  apply verified
  · rw [read_shift,w.digits_ok,w.val_ok]
    exact hn
  · rw [w.digits_ok,hd]

end EllipseRef.Input
