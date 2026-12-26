import Ternary.JackdawFlat

/-! Ordered blocks of mixed coordinates and their restriction. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

/-- Every vertex in this set is mixed, and no witness arrow leaves it. -/
structure Basin (A : List (Box d)) (R : Fin d → Prop) : Prop where
  used : ∃ i, R i
  mixed : ∀ i, R i → Solo A i
  closed : ∀ i j, R i → Joint A i j → R j
  small : ∀ i j k l, R i → R j → R k → R l →
    i≠j → i≠k → j≠k → l=i ∨ l=j ∨ l=k

/-- A given set of coordinates is ranked in blocks of at most three.
Different ranks may have arbitrarily many arrows going downwards. -/
structure Plan (A : List (Box d)) (P : Fin d → Prop) (f : Fin d → Nat) : Prop where
  down : ∀ i j, P i → P j → Joint A i j → f j≤f i
  triple : ∀ i j k l, P i → P j → P k → P l →
    f j=f i → f k=f i → f l=f i → i≠j → i≠k → j≠k → l=i ∨ l=j ∨ l=k

def Series (A : List (Box d)) := ∃ f, Plan A (Solo A) f
def Ranked (A : List (Box d)) := ∃ f, Plan A (Rich A) f

theorem plan_down {i : Fin (d+1)} (r : Child L i A) {P Q f} (h : Plan L P f)
    (w : ∀ j, Q j → P (old i j)) : Plan A Q (fun j => f (old i j)) := by
  constructor
  · intro j k a b t
    exact h.down _ _ (w j a) (w k b) (joint_old r t)
  intro a b c e ha hb hc he t u v x y z
  have l := h.triple _ _ _ _ (w a ha) (w b hb) (w c hc) (w e he) t u v
    (fun k => x (old_inj i _ _ k)) (fun k => y (old_inj i _ _ k))
    (fun k => z (old_inj i _ _ k))
  exact l.imp (old_inj i _ _) (Or.imp (old_inj i _ _) (old_inj i _ _))

theorem descend_series {i : Fin (d+1)} (r : Child L i A) (s : Series L) :
    Series A := by
  obtain ⟨f,h⟩ := s
  exact ⟨_,plan_down r h (fun _ t => solo_old r t)⟩

theorem descend_ranked {i : Fin (d+1)} (r : Child L i A) (s : Ranked L) :
    Ranked A := by
  obtain ⟨f,h⟩ := s
  exact ⟨_,plan_down r h (fun _ t => rich_old r t)⟩

end Ternary.Jackdaw
