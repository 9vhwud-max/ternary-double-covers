import Ternary.DawnFindAxis
import Ternary.DawnMix

/-! The least rooted obstruction, continued over arbitrary tail
partitions. Its four independent test points determine the exact
completion cost; the remaining boxes need not respect the blocks. -/
namespace Ternary.DawnSeal
open Lower Cycle CometCore SupportCode Lift DawnFind Active Active.Refine
set_option maxHeartbeats 3000000
variable {d : Nat}

def one (Q : List (Box d)) := ∀ t, tally Q t = 1

theorem oneBound {Q : List (Box d)} (h : one Q) : 2^d ≤ Q.length := by
  have a : Double (Q++Q) := fun t => by rw [count_join,h]
  have p (x : Window d) : 1 ≤ count Q x := by
    have w := double_mod a x
    rw [show total (Q++Q) (vol x) = total Q (vol x) + total Q (vol x) by simp [total]] at w
    have e : count Q x % 2 = total Q (vol x) % 2 := CometInd.totalMod _ _
    omega
  have y := census_mono 1 1 p
  rw [census_const,Nat.one_mul,census_count] at y
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow];exact y

def parts (X : Box 3 → List (Box d)) (P : List (Box 3)) :=
  P.flatMap fun a => attach (X a) a

def family (X : Box 3 → List (Box d)) := ∀ a ∈ C, one (X a)

def join (p : Point 3) (y : Point d) : Point (d+3) := (p.1,p.2.1,p.2.2.1,y)

theorem coreMass {X : Box 3 → List (Box d)} (h : family X) (p : Point 3) (y : Point d) :
    tally (parts X C) (join p y) = tally C p := by
  suffices ∀ A : List (Box 3), (∀ a ∈ A, one (X a)) →
      tally (parts X A) (join p y) = tally A p from this C h
  intro A
  induction A with
  | nil => exact fun _ => rfl
  | cons b A ih =>
    intro e
    rw [show parts X (b::A) = attach (X b) b ++ parts X A by simp [parts],
      count_join,count_attach,ih (fun a m => e a (List.mem_cons_of_mem b m)),e _ List.mem_cons_self,
      Nat.mul_one]
    rfl

theorem coreSize {X : Box 3 → List (Box d)} (h : family X) :
    5*2^d ≤ (parts X C).length := by
  have u (A : List (Box 3)) (e : ∀ a ∈ A, one (X a)) :
      A.length*2^d ≤ (parts X A).length := by
    induction A with
    | nil => simp
    | cons b A ih =>
      have := ih (fun a m => e a (List.mem_cons_of_mem b m))
      have := oneBound (e _ List.mem_cons_self)
      rw [show parts X (b::A) = attach (X b) b ++ parts X A by simp [parts],
        List.length_append,len_attach,List.length_cons,Nat.succ_mul]
      omega
  exact u C h

def x0 : Point 3 := (0,1,0,())
def x1 : Point 3 := (1,0,1,())
def x2 : Point 3 := (2,2,2,())
def r0 : Point 3 := (0,2,1,())

def probes (b : Box 3) := hit b x0 + hit b x1 + hit b x2 + hit b r0
def avoids (b : Box 3) := ∀ i j k : Fin 3, hit b (i,j,k,()) + tally C (i,j,k,()) ≤ 2

private theorem check : ∀ a b c : Fin 6,
    avoids (symbol a,symbol b,symbol c,()) → probes (symbol a,symbol b,symbol c,()) ≤ 1 := by
  unfold avoids
  decide +kernel

theorem separate (b : Box 3) (h : avoids b) : probes b ≤ 1 := by
  have cap (s : Side) : ∃ i, s = symbol i := by
    cases s with
    | one i | omitOne i => revert i;decide
  obtain ⟨a,b,c,⟨⟩⟩ := b
  obtain ⟨i,rfl⟩ := cap a
  obtain ⟨j,rfl⟩ := cap b
  obtain ⟨k,rfl⟩ := cap c
  exact check i j k h

def tip (b : Box (d+3)) : Box 3 := (b.1,b.2.1,b.2.2.1,())
def rest (b : Box (d+3)) : Box d := b.2.2.2

theorem prod (b : Box (d+3)) (p : Point 3) (y : Point d) :
    hit b (join p y) = hit (tip b) p * hit (rest b) y := by
  simp only [hit,tip,join,rest,Nat.mul_one,Nat.mul_assoc]

private theorem someHit (b : Box d) : ∃ y, hit b y = 1 := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ d ih =>
    obtain ⟨x,e⟩ := ih b.2
    have s (a : Side) : ∃ i, a.hit i = 1 := by
      cases a with
      | one i | omitOne i => revert i; decide
    obtain ⟨i,g⟩ := s b.1
    exact ⟨(i,x),by simp [hit,e,g]⟩

def atPoint (R : List (Box (d+3))) (p : Point 3) : List (Box d) :=
  R.flatMap fun b => List.replicate (hit (tip b) p) (rest b)

theorem atMass (R : List (Box (d+3))) (p : Point 3) (y : Point d) :
    tally (atPoint R p) y = tally R (join p y) := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    rw [show atPoint (b::R) p = List.replicate (hit (tip b) p) (rest b) ++ atPoint R p by
      simp [atPoint],count_join,ih,
      show tally (b::R) (join p y) = hit b (join p y) + tally R (join p y) by simp [tally],prod]
    rcases hitBit (tip b) p with e|e <;> rw [e] <;> simp [tally]

theorem disjointTests (R : List (Box (d+3))) (a : ∀ b ∈ R, avoids (tip b)) :
    (atPoint R x0).length + (atPoint R x1).length + (atPoint R x2).length +
    (atPoint R r0).length ≤ R.length := by
  induction R with
  | nil => exact Nat.le_refl 0
  | cons b R ih =>
    have k := ih (fun c m => a c (List.mem_cons_of_mem b m))
    have w := separate _ (a b List.mem_cons_self)
    have e (p) : (atPoint (b::R) p).length = hit (tip b) p + (atPoint R p).length := by
      simp [atPoint]
    simp only [e,List.length_cons]
    unfold probes at w
    omega

variable {X : Box 3 → List (Box d)} {R : List (Box (d+3))}

theorem completion (x : family X) (h : Double (parts X C ++ R)) (q : Nat)
    (lo : ∀ L : List (Box d), Double L → q ≤ L.length) :
    2^d + 3*q ≤ R.length := by
  have f (p : Point 3) (y : Point d) : tally C p + tally R (join p y) = 2 := by
    rw [←coreMass x p y,←count_join];exact h _
  have g (b) (m : b ∈ R) : avoids (tip b) := by
    obtain ⟨y,e⟩ := someHit (rest b)
    intro i j k
    have a : hit b (join (i,j,k,()) y) ≤ tally R (join (i,j,k,()) y) :=
      CometInd.member (fun c => hit c (join (i,j,k,()) y)) m
    rw [prod b (i,j,k,()) y,e,Nat.mul_one] at a
    have := f (i,j,k,()) y;omega
  have l (p : Point 3) (z : tally C p = 0) : q ≤ (atPoint R p).length := by
    apply lo;intro y;rw [atMass];have := f p y;omega
  have k : one (atPoint R r0) := by
    intro y;rw [atMass];have := f r0 y;have : tally C r0 = 1 := by decide
    omega
  have := oneBound k
  have := l x0 (by decide);have := l x1 (by decide);have := l x2 (by decide)
  have := disjointTests R g;omega

theorem overall (x : family X) (h : Double (parts X C ++ R)) (q : Nat)
    (lo : ∀ L : List (Box d), Double L → q ≤ L.length) :
    6*2^d + 3*q ≤ (parts X C ++ R).length := by
  rw [List.length_append]
  have := coreSize x;have := completion x h q lo;omega

def holes : List (Box 3) :=
  [(.one 0,.one 1,.one 0,()),(.one 1,.one 0,.one 1,()),(.one 2,.one 2,.one 2,())]

def fill (L : List (Box d)) :=
  attach (partition d) v ++ tensor holes L

theorem sharp (x : family X) {L : List (Box d)} (h : Double L) :
    Double (parts X C ++ fill L) ∧ (fill L).length = 2^d + 3*L.length := by
  constructor
  · have w : ∀ i j k : Fin 3, tally C (i,j,k,()) + (hit v (i,j,k,()) +
        tally holes (i,j,k,()) * 2) = 2 := by decide +kernel
    intro t
    rw [count_join,fill,count_join,count_attach,count_tensor,(partition_spec d).2,h,Nat.mul_one]
    obtain ⟨i,j,k,y⟩ := t
    have a := coreMass x (i,j,k,()) y
    exact (congrArg (· + (hit v (i,j,k,()) + tally holes (i,j,k,()) * 2)) a).trans (w i j k)
  · rw [fill,List.length_append,len_attach,len_tensor,(partition_spec d).1]
    rfl

theorem minimalExclusion (x : family X) (h : Double (parts X C ++ R))
    (lo : DawnMix.Ordinary d) : 9*2^d ≤ (parts X C ++ R).length := by
  have := overall x h _ lo
  omega

end Ternary.DawnSeal
