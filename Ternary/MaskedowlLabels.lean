import Ternary.HelmetbirdJoin

/-! Data needed to grow a family of ordinary occurrences. -/
namespace Ternary.Maskedowl
open Cycle Lift
set_option maxHeartbeats 6390000
set_option maxRecDepth 6396

open Palehead Greyshrike Helmetbird
variable {d t : Nat}

/-- The basic resource is an indexed partition cell. -/
structure Pack (d : Nat) where
  Key : Type
  keys : List Key
  box : Key → Box d
  extras : Key → List Key
  score : Key → Nat
  fst : Key → Nat
  snd : Key → Nat

def full (P : Pack d) (x : P.Key) := x :: P.extras x

def ready (P : Pack d) (x : P.Key) : Prop :=
  Works (P.box x) ((P.extras x).map P.box) (P.score x)

def seated (P : Pack d) (x : P.Key) : Prop :=
  (full P x).Nodup ∧ ∀ y ∈ full P x, y ∈ P.keys

structure Valid (P : Pack d) : Prop where
  size : P.keys.length = 2^d
  tiles : ∀ x, tally (P.keys.map P.box) x = 1
  fit : ∀ a ∈ P.keys, seated P a
  continuation : ∀ a ∈ P.keys, ready P a

def seed : Pack 0 where
  Key := Unit
  keys := [()]
  box := fun _ => ()
  extras := fun _ => []
  score := fun _ => 0
  fst := fun _ => 0
  snd := fun _ => 0

theorem valid_seed : Valid seed := by
  refine ⟨rfl, fun _ => rfl, ?_, fun _ _ => idle _⟩
  rintro ⟨⟩ _
  change ([()] : List Unit).Nodup ∧ ∀ y ∈ [()], y ∈ [()]
  simp

end Ternary.Maskedowl
