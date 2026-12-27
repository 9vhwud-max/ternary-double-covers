import Ternary.HawfinchFrame

/-! A joint obstruction on one even projected list. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

def Broad (A : List (Box d)) (i : Fin d) :=
  ∃ j k, j≠k ∧ Joint A i j ∧ Joint A i k

def Heavy (A : List (Box d)) (j : Fin d) :=
  (∃ k, Joint A j k) ∧ (∀ v, 3 ≤ pop A j v) ∧ (Solo A j → Rich A j)

def Relay (L : List (Box (d+1))) (i : Fin (d+1)) :=
  ∃ j, Joint L i (old i j) ∧ Heavy (singles L i) j

def Small (A : List (Box d)) :=
  ∀ i j k l, Solo A i → Solo A j → Solo A k → Solo A l →
    i≠j → i≠k → j≠k → l=i ∨ l=j ∨ l=k

/-- All of these conditions must hold on the same projected list. -/
structure Knot (L : List (Box (d+1))) : Prop where
  even : FlareCut.Balanced L
  many : ¬Small L
  full : ∀ i, Tri L i
  costs : ∀ i, Solo L i → ∀ v, 3 ≤ pop L i v
  demands : ∀ i, Solo L i → Broad L i ∨ Relay L i

def Obstruction (A : List (Box d)) (P : Fin d → Prop) :=
  ∃ n, ∃ L : List (Box (n+1)), ∃ f r, Frame A L f r ∧ Knot L ∧ ∀ i, Solo L i → P (f i)

theorem original {P : Fin (d+1) → Prop} (k : Knot L) (h : ∀ i, Solo L i → P i) :
    Obstruction L P := ⟨d,L,id,id,base_frame L,k,h⟩

theorem trace_back {P : Fin (d+1) → Prop} {Q : Fin d → Prop}
    (c : Child L i A) (s : ∀ j, Q j → P (old i j))
    (h : Obstruction A Q) : Obstruction L P := by
  obtain ⟨n,V,f,r,hr,hk,hp⟩ := h
  exact ⟨n,V,_,_,link (child_frame c) hr,hk,fun k hk => s _ (hp _ hk)⟩

theorem mixed_child (c : Child L i A) (h : ¬Obstruction L (Solo L)) :
    ¬Obstruction A (Solo A) := fun g => h (trace_back c (fun _ => solo_old c) g)

theorem price_child (c : Child L i A) (h : ¬Obstruction L (Rich L)) :
    ¬Obstruction A (Rich A) := fun g => h (trace_back c (fun _ => rich_old c) g)

theorem rank_small (h : Small A) : Series A :=
  ⟨fun _ => 0,fun _ _ _ _ _ => Nat.le_refl _,
   fun i j k l a b c e _ _ _ => h i j k l a b c e⟩

end Ternary.Hawfinch
