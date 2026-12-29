import Ternary.HoneysuckerFork

/-! A rooted price criterion recording all-letter floors and a branching witness at equality. -/
namespace Ternary.Goldeneye
open Lower Chart
set_option maxHeartbeats 3130000
set_option maxRecDepth 4096

open Greylag Rosella
variable {n : Nat} {p : Crane.Cuts n → Nat} {H : Crane.Cuts n → Prop}
/-- One downward-closed family, with a choice of two letters for any next axis. -/
structure Branch (p : Crane.Cuts n → Nat) (H : Crane.Cuts n → Prop) : Prop where
  start : H []
  down : ∀ {X Y : Crane.Cuts n}, H X → Y ⊆ X → H Y
  next : ∀ {X i}, H X → Free X i →
    ∃ a b : Fin 3, a≠b ∧ H ((i,some a)::X) ∧ H ((i,some b)::X)
  high : ∀ {X : Crane.Cuts n}, H X → Valid X → X≠[] →
    ¬Trogon.Starred X ∧ 2^(n-X.length)+1≤p X

/-- The case where the point tests have also been inherited. -/
structure Full (p : Crane.Cuts n → Nat) : Prop where
  first : ∀ i v, 2^(n-1)+1≤p [(i,some v)]
  costs : ∀ {X : Crane.Cuts n}, Valid X → X≠[] → ¬Trogon.Starred X → 2^(n-X.length)≤p X

/-- A rooted obstruction, with no hypothesis on the single stars. -/
structure Alarm (p : Crane.Cuts n → Nat) : Prop where
  pos : 0<n
  rules : Twite.Regular p
  root : p []≤2^n
  first : ∀ i v, 2^(n-1)≤p [(i,some v)]
  costs : ∀ {X : Crane.Cuts n}, Valid X → X≠[] → ¬Trogon.Starred X → 2^(n-X.length)≤p X+1
  tie : p []=2^n → Full p ∨ ∃ H, Branch p H

def Secure (n : Nat) := ∀ p : Crane.Cuts n → Nat, ¬Alarm p

end Ternary.Goldeneye
