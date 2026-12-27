import Ternary.IcterineSlip

/-! A simultaneous purchase for a whole set of outgoing targets. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem buy (p : FlareCut.Balanced L) (i : Fin (d+1))
    (h : ∀ x, Paid L U (KiteFace.star i x))
    (T : List (Fin (d+1))) (s : ∀ y∈T, singlesAt L y≤5) :
    ∃ B : List (Box d), B.length≤T.length ∧
      ∀ x, ¬Paid (singles L i) (singles U i) x →
        ∀ j, axis x j=none → old i j∈T → ∃ b∈B, 0<oddHit x b := by
  induction T with
  | nil =>
    refine ⟨[],Nat.le_refl _,?_⟩
    intro x _ j _ e
    cases e
  | cons a T ih =>
    obtain ⟨B,hb,hg⟩ := ih (fun y hy => s y (List.mem_cons_of_mem _ hy))
    obtain ⟨v,hv⟩ := one_ticket (y:=i) (s a List.mem_cons_self)
    refine ⟨slip L i a v++B,by rw [List.length_append,List.length_cons,slip_cost];omega,?_⟩
    intro x hn j e t
    rcases List.mem_cons.mp t with eq|m
    · subst a
      obtain ⟨c,hc,f⟩ := slip_witness p i x (h x) hn j e v
      exact ⟨c,List.mem_append.mpr (.inl hc),f⟩
    obtain ⟨c,hc,f⟩ := hg x hn j e m
    exact ⟨c,List.mem_append.mpr (.inr hc),f⟩

theorem pay_mem {b : Box d} {x : Window d} (h : b∈A) (q : 0<oddHit x b) :
    0<Active.count A x := by
  unfold Active.count
  induction A with
  | nil => cases h
  | cons a A ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with e|e
    · subst a;omega
    have := ih e
    omega

theorem star_check (p : FlareCut.Balanced L) (h : Fills L U)
    {T : List (Fin (d+1))} (t : ExitSet L i T) (s : ∀ y∈T, singlesAt L y≤5) :
    ∃ B : List (Box d), B.length≤T.length ∧
      CheckAt (singles L i) (singles U i++B) 1 := by
  obtain ⟨B,hb,g⟩ := buy p i (fun x => h _) T s
  refine ⟨B,hb,?_⟩
  intro x hx
  have ap : Active.count (singles U i++B) x =
      Active.count (singles U i) x + Active.count B x := by simp [Active.count,total]
  by_cases a : Paid (singles L i) (singles U i) x
  · unfold Paid at *
    omega
  rcases hx with z|⟨j,e⟩
  · contradiction
  obtain ⟨b,m,f⟩ := g x a j e (t _ ((loss p i x (h _) a).2 j e))
  have := pay_mem m f
  unfold Paid
  omega

end Ternary.Icterine
