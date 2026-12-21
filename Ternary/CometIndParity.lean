import Ternary.CometIndRows

namespace Ternary.CometInd
open Active Active.Refine Lower Chart SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {x : Window d} {b c : Box d}

theorem totalMod {α : Type} (T : List α) (f : α → Nat) :
    total T (fun b => f b % 2) % 2 = total T f % 2 := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [total_cons,total_cons];omega

theorem pairMod (L : List (Box d)) (x : Window d) :
    duos L (lit x) % 2 = duos L (trace x) % 2 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have u : total L (lit x b) % 2 = total L (trace x b) % 2 := totalMod L (trace x b)
    rw [duos,duos];omega

theorem rowParity (h : Double L) (b : Box d) (x : Window d) :
    total L (lit x b) % 2 = 0 := by
  have t := totalMod L (trace x b)
  rw [row h] at t
  unfold lit
  omega

private theorem twice (L : List (Box d)) (x : Window d) :
    total L (fun b => total L (trace x b)) = total L (vol x) + 2 * duos L (trace x) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have e (a) : total (b::L) (trace x a) = trace x b a + total L (trace x a) := by
      rw [total_cons,swap]
    rw [total_cons,funext e,total_plus,ih,total_cons,loop,total_cons,duos]
    omega

theorem oddGraph (h : Double L) (x : Window d) : duos L (lit x) % 2 = 1 := by
  have t := twice L x
  have e (b) : total L (trace x b) = 2 * vol x b := row h x b
  rw [funext e,total_scale] at t
  have := double_mod h x
  rw [pairMod];omega

theorem litSwap (x : Window d) (b c : Box d) : lit x b c = lit x c b := by
  rw [lit,swap,lit]

theorem member {α : Type} {T : List α} {b : α} (f : α → Nat) (m : b ∈ T) :
    f b ≤ total T f := by
  induction T with
  | nil => contradiction
  | cons a T ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl | e
    · omega
    have := ih e;omega

theorem incident (m : b ∈ L) (x : Window d) :
    total L (lit x b) ≤ oddHit x b + duos L (lit x) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rw [duos,total_cons]
    rcases List.mem_cons.mp m with rfl | e
    · simp [lit,loop,oddHit]
    have := ih e
    have := member (lit x a) e
    rw [litSwap x b a];omega

theorem singleEnd (h : Double L) (m : b ∈ L) (n : c ∈ L) (p : lit x b c ≠ 0)
    (s : duos L (lit x) = 1) : oddHit x b = 1 := by
  have := member (lit x b) n
  have := incident m x
  have := rowParity h b x
  unfold oddHit at *;omega

theorem witness {α : Type} {T : List α} {f : α → Nat} (nz : total T f ≠ 0) :
    ∃ b ∈ T, f b ≠ 0 := by
  apply Classical.byContradiction;intro no
  have a := total_le T f (fun _ => 0) (fun b m => by
    have : ¬f b ≠ 0 := fun t => no ⟨b,m,t⟩
    omega)
  rw [total_const] at a;omega

theorem edgeWitness (h : Double L) (x : Window d) :
    ∃ b ∈ L, ∃ c ∈ L, lit x b c ≠ 0 := by
  suffices z : ∀ T : List (Box d), duos T (lit x) ≠ 0 → ∃ b ∈ T, ∃ c ∈ T, lit x b c ≠ 0 from
    z L (by have := oddGraph h x;omega)
  intro T;induction T with
  | nil => simp [duos]
  | cons b T ih =>
    rw [duos];intro t
    by_cases a : total T (lit x b) = 0
    · obtain ⟨u,m,v,n,q⟩ := ih (by omega)
      exact ⟨u,List.mem_cons_of_mem _ m,v,List.mem_cons_of_mem _ n,q⟩
    obtain ⟨v,m,q⟩ := witness a
    exact ⟨b,List.mem_cons_self ..,v,List.mem_cons_of_mem _ m,q⟩

theorem windowCost (h : Double L) (x : Window d) : 3 ≤ count L x + duos L (lit x) := by
  have a := oddGraph h x
  by_cases e : duos L (lit x) = 1
  · obtain ⟨b,m,c,n,q⟩ := edgeWitness h x
    have k : oddHit x b ≤ count L x := member (oddHit x) m
    have := singleEnd h m n q e
    have : count L x % 4 + 2 * carry L x = 2 := carry_formula h x
    omega
  omega

end Ternary.CometInd
