import Ternary.NightjarWeight

/-! A forced exponential surplus of positive terms at every root. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

def rootPrice (A : List (Box d)) (r : Point d) := total A (copies r)
def extra (A : List (Box d)) (r : Point d) := rootPrice A r - 2^d

theorem tag_price (A M : List (Box d)) (r : Point d) :
    priceSum (tag A M) r = rootPrice A r + rootPrice M r := by
  unfold priceSum tag
  rw [Lapwing.join_sum,Lapwing.map_sum,Lapwing.map_sum]
  rfl

theorem flat_price (A : List (Box d)) (r : Point d)
    (q : ∀ a ∈ A, Root.agreement r a ≤ 1) : rootPrice A r = A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have e := ih (fun z j => q z (List.mem_cons_of_mem a j))
    have k : copies r a = 1 := by rw [copies,Nat.sub_eq_zero_of_le (q a List.mem_cons_self)]
    unfold rootPrice at *
    rw [total_cons,k,e,List.length_cons,Nat.add_comm]

theorem clean_tag (A : List (Box d)) : Pure (tag A []) := by
  intro b e
  simp only [tag,List.map_nil,List.append_nil,List.mem_map] at e
  obtain ⟨_,_,rfl⟩ := e
  rfl

theorem as_tag {A : List (Box d)} (h : Double A) : Covers (tag A []) := by
  apply tag_covers
  intro x
  rw [h x]
  rfl

theorem as_surplus {A : List (Box d)} (h : Double A) (r : Point d) :
    maskSum d (gap (tag A []) r) = extra A r ∧ extra A r + 2^d = rootPrice A r := by
  have e := surplus (as_tag h) r
  rw [tag_price,show rootPrice [] r = 0 by rfl] at e
  unfold extra;omega

theorem quantitative {A : List (Box d)} (h : Double A) (r : Point d) :
    2^d ≤ (d+7)*extra A r ∧ 2^d ≤ (2*d+3)*extra A r := by
  rw [← (as_surplus h r).1]
  exact ⟨weighted (as_tag h) (clean_tag _) r,pure_level (as_tag h) (clean_tag _) r⟩

theorem one_match {A : List (Box d)} (h : Double A) (r : Point d)
    (q : ∀ a ∈ A, Root.agreement r a ≤ 1) :
    2^d ≤ (d+7)*(A.length - 2^d) := by
  have t := (quantitative h r).1
  rw [extra,flat_price A r q] at t
  exact t

theorem zero_match {A : List (Box d)} (h : Double A) (r : Point d)
    (q : ∀ a ∈ A, Root.agreement r a = 0) :
    2*2^d ≤ (d+4)*(A.length - 2^d) := by
  have p : Bare (tag A []) r := by
    intro b e
    simp only [tag,List.map_nil,List.append_nil,List.mem_map] at e
    obtain ⟨u,m,rfl⟩ := e
    exact q u m
  have t := none_level (as_tag h) (clean_tag _) p
  rw [(as_surplus h r).1,extra,flat_price A r (fun a m => by rw [q a m];decide)] at t
  exact t

end Ternary.Nightjar
