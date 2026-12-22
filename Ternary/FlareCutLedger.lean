import Ternary.FlareCutEven

/-! Joint price via arbitrary parity completions and cancellation on signed cuts. -/
namespace Ternary.FlareCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open DawnMix EmberPattern EmberLedger
open scoped Classical
set_option maxHeartbeats 2000000
variable {d : Nat} {L A B : List (Box d)}


def Matches (A H : List (Box d)) := ∀ t, tally A t % 2 = tally H t % 2

theorem joined {H : List (Box d)} (h : Matches L H) : Balanced (L++H) := by
  intro t
  rw [Cycle.count_join]
  have := h t
  omega

theorem minimum {u : Point d → Nat} {a b : Nat} (p : Pays u a) (q : Pays u b) :
    Pays u (min a b) := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.min_eq_left h];exact p
  rw [Nat.min_eq_right h];exact q

/-- Negative and positive parts of a signed cut interact only through
their own internal edges. Cross-edges, however numerous, are free. -/
theorem mono {u v : Point d → Nat} {a : Nat} (p : Pays v a)
    (h : Matches A B) (split : ∀ t, u t + tally B t = v t + tally A t) :
    Pays u (a+6*(CometInd.edges A + CometInd.edges B)) := by
  have y (x : Window d) : EmberLedger.charge u x ≤ EmberLedger.charge v x +
        (duos A (lit x) + duos B (lit x)) := by
    have z := signedRule h x
    have w := congrArg (mass x) (funext split)
    rw [mass_add,mass_add,mass_tally,mass_tally] at w
    unfold EmberLedger.charge fuel
    split <;> split <;> omega
  have w := census_mono 1 1 y
  rw [census_add,census_add,liveCount,liveCount] at w
  unfold Pays at p ⊢
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 6,Nat.mul_add (2^d)];omega

noncomputable def tariff (L H : List (Box d)) :=
  3*total H (fun b => 2+pairs b) +
    min (2*((L++H).length + CometInd.edges (L++H))) (6*(CometInd.edges L+CometInd.edges H))

theorem parityPrice {H : List (Box d)} (h : Matches L H) : Pays (tally L) (tariff L H) := by
  have p := graphEven (joined h)
  have b := boxes H
  have q : Pays (tally L)
      (2*((L++H).length + CometInd.edges (L++H)) + 3*total H (fun b => 2+pairs b)) :=
    combine p b (Or.inr fun t => (Cycle.count_join L H t).symm)
  rw [Nat.add_comm] at q
  have z := mono (u:=tally L) b h (fun t => Nat.add_comm ..)
  unfold tariff
  rcases Nat.le_total (2*((L++H).length + CometInd.edges (L++H)))
      (6*(CometInd.edges L+CometInd.edges H)) with a|a
  · rw [Nat.min_eq_left a]; exact q
  rw [Nat.min_eq_right a];exact z

variable {W S M : List (Box (d+3))}

/-- All local choices are independent and can simultaneously charge the same completion. -/
theorem joint (h : Mixed (W++S) M) (p : Pairs W)
    (H : I → I → I → List (Box d)) (a : ∀ i j k, Matches (piece S i j k) (H i j k)) :
    54*2^d ≤ 6*(W.length + DawnMix.cost M) +
      cube (fun i j k => tariff (piece S i j k) (H i j k)) := by
  have y (i j k) : Pays (EmberLedger.residual S M i j k)
      (tariff (piece S i j k) (H i j k)+6*(piece M i j k).length) :=
    combine (parityPrice (a i j k)) (masks (piece M i j k)) (Or.inl fun _ => rfl)
  have u := jointPrice h p y
  rw [cubeAdd,EmberLedger.scale,lengths] at u
  omega

theorem sufficient (h : Mixed (W++S) M) (p : Pairs W)
    (H : I → I → I → List (Box d)) (a : ∀ i j k, Matches (piece S i j k) (H i j k))
    (cheap : 6*DawnMix.cost M + cube (fun i j k => tariff (piece S i j k) (H i j k))
        ≤ 6*(S.length + M.length + 2^d)) :
    2^(d+3) ≤ (W++S).length + M.length := by
  have := joint h p H a
  rw [Nat.pow_add,List.length_append];omega

end Ternary.FlareCut
