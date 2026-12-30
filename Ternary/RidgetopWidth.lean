import Ternary.RidgetopMarks

/-! A common-column bound for each triple of rows. -/
namespace Ternary.Ridgetop
open Lower Chart
set_option maxHeartbeats 5910000
set_option maxRecDepth 5916

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen
open Olivewing
open Bluehood
open Redcrest
variable {m : Fin d} {q : Nat}

/-- A row is the moving axis. At one destination, a letter fixes every source. -/
structure Entry (L : List (Box d)) (q : Nat) (a : Ink) (z : Window d) (i k : Fin d) : Prop where
  ray : Ray L (child z k a) z i k
  cut : rowLoss L i (child z k a) ≤ q

def depth (L : List (Box d)) (z : Window d) (i k l : Fin d) :=
  sumI (fun j => shower L i j k l z)

structure ClearPair (L : List (Box d)) (q : Nat) (z : Window d) (i k l : Fin d) : Prop where
  diff : k≠l
  clear : dirty L i k l z=0
  shallow : depth L z i k l ≤ q

structure Triangle (L : List (Box d)) (q : Nat) (a : Ink) (z : Window d)
    (k l m i : Fin d) : Prop where
  ek : Entry L q a z i k
  el : Entry L q a z i l
  em : Entry L q a z i m
  kl : ClearPair L q z i k l
  km : ClearPair L q z i k m
  lm : ClearPair L q z i l m

theorem triangle_pair (h : Double L)
    (p : Triangle L q a z k l m i) (s : Triangle L q a z k l m j) :
    1 ≤ blemish L i j (child z k a) + blemish L i j (child z l a) +
        blemish L i j (child z m a) + shower L i j k l z +
        shower L i j k m z + shower L i j l m z := by
  apply Nat.le_of_not_gt
  intro g
  exact three_rows h (marked_choice h p.ek.ray s.ek.ray (by omega))
    (marked_choice h p.el.ray s.el.ray (by omega))
    (marked_choice h p.em.ray s.em.ray (by omega))
    ⟨p.kl.diff,p.kl.clear,s.kl.clear,by omega⟩
    ⟨p.km.diff,p.km.clear,s.km.clear,by omega⟩
    ⟨p.lm.diff,p.lm.clear,s.lm.clear,by omega⟩

/-- The test on each row includes the diagonal. Thus even the first column costs a unit. -/
theorem triple_width (h : Double L) (q : Nat) (a : Ink) (z : Window d) (k l m : Fin d) :
    sumI (fun j => test (Triangle L q a z k l m j)) ≤ 6*q := by
  by_cases e : ∃ i, Triangle L q a z k l m i
  · obtain ⟨i,p⟩ := e
    have f (j : Fin d) : test (Triangle L q a z k l m j) ≤
        blemish L i j (child z k a) + blemish L i j (child z l a) +
        blemish L i j (child z m a) + shower L i j k l z +
        shower L i j k m z + shower L i j l m z := by
      by_cases g : Triangle L q a z k l m j
      · rw [yes g]; exact triangle_pair h p g
      rw [no g]; exact Nat.zero_le _
    have t := sumI_mono f
    simp only [sumI_add] at t
    have hk := p.ek.cut
    have hl := p.el.cut
    have hm := p.em.cut
    have hkl := p.kl.shallow
    have hkm := p.km.shallow
    have hlm := p.lm.shallow
    unfold rowLoss at hk hl hm
    unfold depth at hkl hkm hlm
    omega
  have t (j : Fin d) : test (Triangle L q a z k l m j)=0 := no (fun g => e ⟨j,g⟩)
  simp only [t,sumI_zero,Nat.zero_le]

end Ternary.Ridgetop
