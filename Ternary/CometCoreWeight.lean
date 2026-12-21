import Ternary.CometIndJoint

/-! Odd trace weight of a partial double cover. The support need not be a box. -/
namespace Ternary.CometCore
open Active Active.Refine Lower Chart SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1500000
variable {d : Nat} {L : List (Box d)}

def Twice (L : List (Box d)) := ∀ t, tally L t = 0 ∨ tally L t = 2
def bit (L : List (Box d)) (x : Window d) := (total L (vol x) / 2) % 2
def weight (L : List (Box d)) := census 1 1 (bit L)

theorem full (h : Double L) : weight L = 2^d * 2^d := by
  have a : bit L = fun _ => 1 := by
    funext x
    have := double_mod h x
    unfold bit
    omega
  rw [weight,a,census_const,←Nat.mul_pow,Nat.mul_one,Nat.one_mul]

theorem even (h : Twice L) (x : Window d) : total L (vol x) % 2 = 0 := by
  have a : tally L = fun t => 2*(tally L t/2) := by
    funext t; have := h t;omega
  rw [←mass_tally,a,mass_mul]
  omega

theorem hitBit (b : Box d) (t : Point d) : hit b t = 0 ∨ hit b t = 1 := by
  induction d with
  | zero => exact Or.inr rfl
  | succ d ih =>
    rw [hit];rcases ih b.2 t.2 with e|e
    · simp [e]
    simp only [e,Nat.mul_one]
    cases b.1 <;> simp [Side.hit] <;> grind

private theorem rowT (h : Twice L) (b : Box d) (hb : b ∈ L) (x : Window d) :
    total L (trace x b) = 2*vol x b := by
  have a (T : List (Box d)) :
      total T (trace x b) = mass x (fun t => hit b t * tally T t) := by
    induction T with
    | nil =>
      have y := mass_mul x 0 (fun _ => 1)
      simpa [tally] using y.symm
    | cons c T ih =>
      have y (t) : tally (c::T) t = hit c t + tally T t := by simp [tally]
      simp only [y,Nat.mul_add,mass_add,total_cons,ih,trace];rfl
  have z (t) : hit b t * tally L t = 2*hit b t := by
    have u : hit b t ≤ tally L t := member (fun c => hit c t) hb
    have := h t
    rcases hitBit b t with e|e <;> rw [e] <;> simp <;> omega
  rw [a,funext z,mass_mul,mass_hit]

private theorem twiceT (A : List (Box d)) (x : Window d) :
    total A (fun b => total A (trace x b)) = total A (vol x) + 2 * duos A (trace x) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have e (a) : total (b::A) (trace x a) = trace x b a + total A (trace x a) := by
      rw [total_cons,swap]
    rw [total_cons,funext e,total_plus,ih,total_cons,loop,total_cons,duos]
    omega

theorem edgeBit (h : Twice L) (x : Window d) :
    duos L (lit x) % 2 = bit L x := by
  have e : total L (fun b => total L (trace x b)) = total L (fun b => 2*vol x b) :=
    Nat.le_antisymm (total_le L _ _ fun b m => Nat.le_of_eq (rowT h b m x))
      (total_le L _ _ fun b m => Nat.le_of_eq (rowT h b m x).symm)
  rw [twiceT,total_scale] at e
  rw [pairMod,bit];omega

private theorem present (x : Window d) (u : duos L (lit x) ≠ 0) :
    ∃ b ∈ L, ∃ c ∈ L, lit x b c ≠ 0 := by
  induction L with
  | nil => simp [duos] at u
  | cons b T ih =>
    rw [duos] at u
    by_cases a : total T (lit x b) = 0
    · obtain ⟨v,m,w,n,q⟩ := ih (by omega)
      exact ⟨v,List.mem_cons_of_mem _ m,w,List.mem_cons_of_mem _ n,q⟩
    obtain ⟨v,m,q⟩ := witness a
    exact ⟨b,List.mem_cons_self ..,v,List.mem_cons_of_mem _ m,q⟩

theorem localCost (h : Twice L) (x : Window d) :
    3 * bit L x ≤ count L x + duos L (lit x) := by
  have a := edgeBit h x
  by_cases e : duos L (lit x) = 1
  · obtain ⟨b,m,c,n,q⟩ := present x (L:=L) (by omega)
    have k : oddHit x b ≤ count L x := member (oddHit x) m
    have u := member (lit x b) n
    have v := incident m x
    have w := totalMod L (trace x b)
    rw [rowT h b m] at w
    have z : count L x % 2 = 0 := (totalMod L (vol x)).trans (even h x)
    change total L (lit x b) % 2 = _ at w
    unfold oddHit at k v
    omega
  omega

theorem density (h : Twice L) : 3*weight L ≤ 2^d*(L.length + CometInd.edges L) := by
  have a := census_mono 1 1 (localCost h)
  rw [census_mul,census_add,census_count,liveCount] at a
  rw [Nat.mul_add]
  exact a

end Ternary.CometCore
