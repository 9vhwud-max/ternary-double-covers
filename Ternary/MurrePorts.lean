import Ternary.MurreStart

/-! Align the transverse requests; the chosen layer gets to select the common port. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def requests (f : Point (d+1) → Nat) (p : Point (d+1)) (j : Fin 3) :=
  ask (weight f % 2) p.1 j

def carry (f : Point (d+1) → Nat) (p : Point (d+1)) (j : Fin 3) :=
  (weight (Row f j) + requests f p j) % 2

theorem carry_balance (f : Point (d+1) → Nat) (p : Point (d+1)) :
    Balance (carry f p) := by
  apply balance_small
  · intro i; unfold carry;omega
  · have a : size3 (requests f p) = weight f % 2 := ask_sum _ _
    have b := split_weight f
    simp only [size3,carry] at a b ⊢
    omega

def Ports (f : Point (d+1) → Nat) (p : Point (d+1)) (q : Point d) (i : Fin 3) :=
  Match (Row f i) (fun x => requests f p i * pin p.2 x + carry f p i * pin q x)

theorem other {f : Point (d+1) → Nat} {p : Point (d+1)} {i : Fin 3} (q : Point d)
    (k : i ≠ p.1) (s : OpenAt (Row f i)) : Ports f p q i := by
  have e : requests f p i = 0 := by simp [requests,ask,Side.hit,k]
  simpa [Ports,carry,e] using s q

theorem target {f : Point (d+1) → Nat} (v : Valid f) (p : Point (d+1))
    (s : OpenAt (Row f p.1)) : ∃ q, Ports f p q p.1 := by
  by_cases e : requests f p p.1 = 0
  · exact ⟨p.2,by simpa [Ports,carry,e] using s p.2⟩
  have a : requests f p p.1 = 1 := by
    have b : requests f p p.1 ≤ weight f % 2 := ask_le _ _ _
    omega
  by_cases h : weight (Row f p.1) % 2 = 0
  · obtain ⟨q,u⟩ := second_port (fun x => v (p.1,x)) s h p.2
    have k : carry f p p.1 = 1 := by unfold carry; rw [a];omega
    exact ⟨q,by simpa [Ports,k,a] using u⟩
  · have j : weight (Row f p.1) % 2 = 1 := by omega
    have k : carry f p p.1 = 0 := by unfold carry;rw [a];omega
    exact ⟨p.2,by simpa [Ports,k,a,j] using s p.2⟩

theorem align {f : Point (d+1) → Nat} (v : Valid f) (p : Point (d+1))
    (s : ∀ i, OpenAt (Row f i)) : ∃ q, ∀ i, Ports f p q i := by
  obtain ⟨q,e⟩ := target v p (s p.1)
  refine ⟨q,fun i => ?_⟩
  by_cases k : i = p.1
  · subst i;exact e
  · exact other q k (s i)

end Ternary.Murre
