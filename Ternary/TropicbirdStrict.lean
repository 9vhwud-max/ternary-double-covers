import Ternary.TropicbirdRate

/-! A new sufficient condition with arbitrary higher matching layers. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def highCount (r : Point d) (a : Item d) := if 2 ≤ matchesAt r a.1 then 1 else 0

theorem partition (L : List (Item d)) (r : Point d) :
    total L (base r) + total L (active r) + total L (highCount r) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [total_cons,List.length_cons,base,active,highCount] at *
    split <;> split <;> split <;> omega

theorem budget (q : Twice L) (co : Compatible L r) :
    2*2^d + 2*total L (highCount r) + total L (extra r) ≤ 2*L.length := by
  have := joint_budget q co
  have := partition L r
  omega

theorem mixed {S M : List (Box d)} (q : DawnMix.Mixed S M)
    (h : Compatible (tag S M) r) :
    2*2^d + 2*total (tag S M) (highCount r) + total (tag S M) (extra r) ≤
      2*(S.length+M.length) := by
  rw [← tag_len]
  exact budget (tagged S M q) h

theorem strict {B : List (Box d)} (q : Double B)
    (h : Compatible (tag B []) r) : 2^d < B.length := by
  by_cases m : ∀ b ∈ B, matchesAt r b ≤ 1
  · exact Root.root_strict q r m
  have e : 0 < total (tag B []) (highCount r) := by
    by_cases e : 0 < total (tag B []) (highCount r)
    · exact e
    apply False.elim
    apply m
    intro b hb
    have x : (b,false) ∈ tag B [] := by simp [tag,hb]
    have u := member_le x (highCount r)
    change (if 2 ≤ matchesAt r b then 1 else 0) ≤ _ at u
    split at u <;> omega
  have v := budget (ordinary B q) h
  rw [tag_len,List.length_nil] at v
  omega

theorem inexpensive {B : List (Box d)} (q : Double B) (r : Point d)
    (h : ∀ c ∈ B, matchesAt r c = 1 → bridges r c = 0) : 2^d < B.length := by
  apply strict q (r := r)
  apply Gentle.compatible
  apply affordable
  intro e he u
  simp [tag] at he
  obtain ⟨c,hc,rfl⟩ := he
  exact ⟨rfl,h c hc u⟩

/-- Every failure must produce a pair of actual interacting occurrences at every root. -/
theorem obstruction (q : Twice L) (r : Point d) (v : L.length < 2^d) :
    ∃ a ∈ L, ∃ e ∈ L, matchesAt r a.1 = 0 ∧ matchesAt r e.1 = 1 ∧
      2 < units a * 2^(bridges r a.1) ∧
      0 < layer r a.1 e.1 1 ∧ 1 < firstFee r e ∧ bridges r a.1 < 4 * firstFee r e := by
  by_cases b : ∃ a ∈ L, ∃ e ∈ L, matchesAt r a.1 = 0 ∧ matchesAt r e.1 = 1 ∧
      2 < units a * 2^(bridges r a.1) ∧
      0 < layer r a.1 e.1 1 ∧ 1 < firstFee r e ∧ bridges r a.1 < 4 * firstFee r e
  · exact b
  have h : Gentle L r := by
    intro a ha g ag e he u
    unfold edge at u
    split at u
    · rename_i m
      by_cases z : firstFee r e ≤ 1
      · exact .inl z
      right
      by_cases c : 4 * firstFee r e ≤ bridges r a.1
      · exact c
      · exact False.elim (b ⟨a,ha,e,he,g,m,ag,by omega,by omega,by omega⟩)
    · contradiction
  have := budget q h.compatible
  omega

end Ternary.Tropicbird
