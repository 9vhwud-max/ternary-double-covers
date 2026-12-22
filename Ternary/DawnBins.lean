import Ternary.DawnMix

/-! A three-axis reduction using the nine ordered pairs of omitted
letters. All incidences may depend on the remaining coordinates. -/
namespace Ternary.DawnMix
open Lower Chart
set_option maxHeartbeats 2500000
variable {d : Nat}
abbrev Letter := Fin 3
def tri (f : Letter → Nat) := f 0 + f 1 + f 2
def grid (f : Letter → Letter → Nat) := tri fun i => tri (f i)
def size (s : Side) := tri s.hit
def om (s : Side) (i : Letter) := 1-s.hit i

def tail (b : Box (d+3)) : Box d := b.2.2.2
def line (b : Box (d+3)) (i j : Letter) := b.1.hit i * b.2.1.hit j * size b.2.2.1
def tag (b : Box (d+3)) (i j : Letter) := om b.1 i * om b.2.1 j

def Pairs (A : List (Box (d+3))) := ∀ b ∈ A,
  size b.1 = 2 ∧ size b.2.1 = 2 ∧ size b.2.2.1 = 2
def Points (A : List (Box (d+3))) := ∀ b ∈ A,
  size b.1 = 1 ∧ size b.2.1 = 1 ∧ size b.2.2.1 = 1

def bins (A : List (Box (d+3))) (f : Box (d+3) → Letter → Letter → Nat)
    (i j : Letter) : List (Box d) :=
  A.flatMap fun b => List.replicate (f b i j) (tail b)

def cost (A : List (Box (d+3))) := grid fun i j => (bins A line i j).length

private theorem sumCopies (n : Nat) (b : Box d) (t : Point d) :
    tally (List.replicate n b) t = n*hit b t := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ,Nat.succ_mul]
    simp [tally] at ih ⊢;omega

theorem binTally (A : List (Box (d+3))) (f : Box (d+3) → Letter → Letter → Nat)
    (i j : Letter) (t : Point d) :
    tally (bins A f i j) t = total A (fun b => f b i j * hit (tail b) t) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    rw [show bins (b::A) f i j = List.replicate (f b i j) (tail b) ++ bins A f i j by
      simp [bins],Cycle.count_join,sumCopies,ih,total_cons]

theorem binLength (A : List (Box (d+3))) (f : Box (d+3) → Letter → Letter → Nat) :
    grid (fun i j => (bins A f i j).length) = total A (fun b => grid (f b)) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have w (i j) : (bins (b::A) f i j).length = f b i j + (bins A f i j).length := by
      simp [bins]
    simp only [w,total_cons,←ih]
    simp only [grid,tri]
    omega

theorem price (A : List (Box (d+3))) :
    cost A = total A (fun b => size b.1 * size b.2.1 * size b.2.2.1) := by
  have w (b : Box (d+3)) : grid (line b) =
      size b.1 * size b.2.1 * size b.2.2.1 := by
    unfold grid tri line size;unfold tri;grind
  rw [cost,binLength,funext w]

theorem pointPrice {A : List (Box (d+3))} (h : Points A) : cost A = A.length := by
  rw [price]
  induction A with
  | nil => rfl
  | cons b A ih =>
    obtain ⟨a,c,e⟩ := h b List.mem_cons_self
    rw [total_cons,a,c,e,ih (fun t m => h t (List.mem_cons_of_mem b m)),List.length_cons]
    omega

private theorem omSum : ∀ b : Side, size b = 2 → tri (om b) = 1 := by
  intro b;cases b with
  | one v | omitOne v => revert v;decide

theorem tagCount {A : List (Box (d+3))} (h : Pairs A) :
    grid (fun i j => (bins A tag i j).length) = A.length := by
  rw [binLength]
  induction A with
  | nil => rfl
  | cons b A ih =>
    obtain ⟨a,c,_⟩ := h b List.mem_cons_self
    have q : grid (tag b) = 1 := by
      have g := omSum _ a;have y := omSum _ c
      rw [show grid (tag b) = tri (om b.1) * tri (om b.2.1) by unfold grid tag tri;grind,g,y]
    rw [total_cons,q,ih (fun t m => h t (List.mem_cons_of_mem b m)),List.length_cons]
    omega

theorem lineTally (A : List (Box (d+3))) (i j : Letter) (t : Point d) :
    tally (bins A line i j) t =
      tri (fun k => tally A (i,j,k,t)) := by
  rw [binTally]
  induction A with
  | nil => rfl
  | cons b A ih =>
    have w (k) : tally (b::A) (i,j,k,t) = hit b (i,j,k,t) + tally A (i,j,k,t) := by simp [tally]
    rw [total_cons,ih]
    simp only [tri,w,line,tail,hit,size]
    grind

def Six (A : List (Box (d+3))) := ∀ t : Point d,
  total A (fun b => hit (tail b) t) = 6
def row (A : List (Box (d+3))) (i : Letter) (t : Point d) :=
  total A fun b => om b.1 i * hit (tail b) t
def col (A : List (Box (d+3))) (j : Letter) (t : Point d) :=
  total A fun b => om b.2.1 j * hit (tail b) t

private theorem side : ∀ s t : Side, ∀ i j : Letter,
    s.hit i * t.hit j + om s i + om t j = 1 + om s i * om t j := by
  intro s t;cases s with
  | one v | omitOne v =>
    cases t with
    | one u | omitOne u => revert v u;decide

theorem accounting {A : List (Box (d+3))} (h : Pairs A) (t : Point d) (i j : Letter) :
    tally (bins A line i j) t + 2*row A i t + 2*col A j t =
      2*total A (fun b => hit (tail b) t) + 2*tally (bins A tag i j) t := by
  rw [binTally,binTally]
  unfold row col
  induction A with
  | nil => rfl
  | cons b A ih =>
    have a := ih (fun c m => h c (List.mem_cons_of_mem b m))
    have g := congrArg (· * hit (tail b) t) (side b.1 b.2.1 i j)
    have c := (h _ List.mem_cons_self).2.2
    simp only [total_cons,line,tag,c] at a ⊢
    grind

theorem totals {A : List (Box (d+3))} (h : Pairs A) (t : Point d) :
    tri (fun i => row A i t) = total A (fun b => hit (tail b) t) ∧
    tri (fun j => col A j t) = total A (fun b => hit (tail b) t) ∧
    (∀ i, tri (fun j => tally (bins A tag i j) t) = row A i t) ∧
    (∀ j, tri (fun i => tally (bins A tag i j) t) = col A j t) := by
  simp only [binTally]
  induction A with
  | nil => exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  | cons b A ih =>
    obtain ⟨a,c,_⟩ := h b List.mem_cons_self
    have g := omSum _ a;have y := omSum _ c
    obtain ⟨u,v,p,q⟩ := ih (fun e m => h e (List.mem_cons_of_mem _ m))
    unfold row col at *
    simp only [tri,total_cons,tag] at *
    have z := congrArg (· * hit (tail b) t) g
    have r := congrArg (· * hit (tail b) t) y
    refine ⟨by grind,by grind,fun i => ?_,fun j => ?_⟩
    · have := p i
      have := congrArg (om b.1 i * ·) r
      grind
    · have := q j
      have := congrArg (om b.2.1 j * ·) z
      grind

end Ternary.DawnMix
