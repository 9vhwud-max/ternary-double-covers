import Ternary.CometIndParity

namespace Ternary.CometInd
open Active Active.Refine Lower Chart SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {x : Window d} {b c : Box d}

noncomputable def edges (L : List (Box d)) := duos L adj

theorem allPairs (f : Window d → Box d → Box d → Nat) (L : List (Box d)) :
    census 1 1 (fun x => duos L (f x)) =
      duos L (fun b c => census 1 1 (fun x => f x b c)) := by
  induction L with
  | nil => simp [duos,census_const]
  | cons b L ih =>
    simp only [duos,census_add,ih]
    rw [census_total 1 1 L (fun x c => f x b c)]

theorem scale (L : List (Box d)) (f : Box d → Box d → Nat) (r : Nat) :
    duos L (fun b c => r*f b c) = r*duos L f := by
  induction L with
  | nil => simp [duos]
  | cons b L ih => simp only [duos,total_scale,Nat.mul_add,ih]

theorem liveCount (L : List (Box d)) :
    census 1 1 (fun x => duos L (lit x)) = 2^d*edges L := by
  rw [allPairs]
  simp only [amount,scale,edges]

/-- The ordinary box-intersection graph has at least 3·2^d-m edges. -/
theorem graph (h : Double L) : 3*2^d ≤ L.length + edges L := by
  have a := census_mono 1 1 (windowCost h)
  rw [census_const,census_add,census_count,liveCount] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,Nat.mul_add]
  exact a

theorem sparse (h : Double L) (p : edges L ≤ 2*L.length) : 2^d ≤ L.length := by
  have := graph h;omega

/-- Capacity for the two endpoints to be marked on the same window. -/
noncomputable def capacity (x : Window d) (b c : Box d) :=
  adj b c * (oddHit x b * oddHit x c)

private theorem bound (h : Double L) (x : Window d) :
    3 ≤ duos L (lit x) + 2*duos L (capacity x) := by
  have a := oddGraph h x
  by_cases q : duos L (lit x) = 1
  case neg => omega
  have t (b) (m : b ∈ L) (c) (n : c ∈ L) : lit x b c ≤ capacity x b c := by
    by_cases e : lit x b c = 0
    · simp [e]
    have p : live b c := Classical.byContradiction (fun k => e (vanished k x))
    have u := singleEnd h m n e q
    have v := singleEnd h n m (by rw [litSwap];exact e) q
    simp [capacity,adj,p,u,v]
    unfold lit;omega
  have y (T : List (Box d)) (sub : ∀ b ∈ T, b ∈ L) :
      duos T (lit x) ≤ duos T (capacity x) := by
    induction T with
    | nil => exact Nat.le_refl _
    | cons b T ih =>
      have k : ∀ c ∈ T, c ∈ L := fun c n => sub c (List.mem_cons_of_mem _ n)
      rw [duos,duos]
      exact Nat.add_le_add (total_le _ _ _ (fun c n => t b (sub b (List.mem_cons_self ..)) c (k c n))) (ih k)
  have := y L (fun _ m => m)
  omega

theorem reduced (h : Double L) :
    3*4^d ≤ 2^d*edges L + 2*duos L (fun b c => adj b c * jointSize b c) := by
  have a := census_mono 1 1 (bound h)
  rw [census_const,census_add,census_mul,liveCount,allPairs] at a
  simp only [capacity,census_mul,jointSize] at a ⊢
  exact a

theorem separated (h : Double L) (k : Nat)
    (sep : ∀ b ∈ L, ∀ c ∈ L, live b c → b ≠ c → k ≤ dist b c)
    (distinct : L.Nodup) :
    3*2^k*2^d ≤ (2^k+2)*edges L := by
  have row (T : List (Box d)) (s : ∀ b ∈ T, b ∈ L) (nd : T.Nodup) :
      2^k*duos T (fun b c => adj b c * jointSize b c) ≤ 2^d*duos T adj := by
    induction T with
    | nil => simp [duos]
    | cons b T ih =>
      have u := List.nodup_cons.mp nd
      have l : ∀ c ∈ T, c ∈ L := fun c n => s c (List.mem_cons_of_mem _ n)
      rw [duos,duos,Nat.mul_add,Nat.mul_add]
      refine Nat.add_le_add ?_ (ih l u.2)
      rw [←total_scale,←total_scale]
      apply total_le
      intro c n
      by_cases a : live b c
      · simp only [adj,ite_eq_left a,Nat.one_mul,Nat.mul_one]
        have v := sep b (s b (List.mem_cons_self ..)) c (l c n) a (fun z => u.1 (z.symm ▸ n))
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) v)) (pairDiscount b c)
      simp [adj,a]
  have y := row L (fun _ m => m) distinct
  change _ ≤ 2^d*edges L at y
  have a := Nat.mul_le_mul_left (2^k) (reduced h)
  rw [Nat.mul_add,Nat.mul_left_comm (2^k) 2] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [show 2^d * (3 * 2^k * 2^d) = 2^k*(3*4^d) by
    rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]];ac_rfl,
    Nat.add_mul,Nat.mul_add,Nat.mul_left_comm (2^d) (2^k),
    Nat.mul_left_comm (2^d) 2]
  omega

end Ternary.CometInd
