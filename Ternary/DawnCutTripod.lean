import Ternary.CometCore

/-! A three-edge obstruction on the actual graph of intersections. -/
namespace Ternary.DawnCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat} {L : List (Box d)} {x : Window d}

/-- An arbitrary nonnegative integer charge. Every compatible triangle
must have sum at least k; no diagonal convention is needed. -/
def TrianglePrice (L : List (Box d)) (k : Nat) (p : Box d → Box d → Nat) :=
  (∀ b c, p b c = p c b) ∧
  ∀ b ∈ L, ∀ c ∈ L, ∀ a ∈ L, b ≠ c → b ≠ a → c ≠ a →
    live b c → live b a → live c a → k ≤ p b c + p b a + p c a

def Paid (p : Box d → Box d → Nat) (L : List (Box d)) (x : Window d) :=
  duos L (fun b c => p b c * lit x b c)

noncomputable def budget (p : Box d → Box d → Nat) (L : List (Box d)) :=
  duos L (fun b c => p b c * adj b c)

theorem priceTotal (p : Box d → Box d → Nat) (L : List (Box d)) :
    census 1 1 (Paid p L) = 2^d * budget p L := by
  unfold Paid budget
  rw [allPairs (fun x b c => p b c * lit x b c)]
  simp only [census_mul,amount,Nat.mul_left_comm _ (2^d),scale]

variable {f : Box d → Box d → Nat}

theorem rowBudget (s : ∀ b c, f b c = f c b) {b : Box d}
    (m : b ∈ L) (z : f b b = 0) : total L (f b) ≤ duos L f := by
  induction L with
  | nil => contradiction
  | cons a A ih =>
    rw [total_cons,duos]
    rcases List.mem_cons.mp m with rfl|n
    · omega
    have := ih n
    have y := member (f a) n
    rw [s b a];omega

theorem onePair {G : Box d → Box d → Nat} {f : Box d → Box d → Nat}
    (h : duos L (G) ≠ 0) :
    ∃ b ∈ L, ∃ c ∈ L, G b c ≠ 0 ∧ f b c ≤ duos L f := by
  induction L with
  | nil => simp [duos] at h
  | cons b A ih =>
    rw [duos] at h
    by_cases a : total A (G b) = 0
    · obtain ⟨v,m,w,n,q,y⟩ := ih (by omega)
      exact ⟨v,List.mem_cons_of_mem _ m,w,List.mem_cons_of_mem _ n,q,
        by rw [duos];omega⟩
    obtain ⟨v,m,q⟩ := witness a
    exact ⟨b,List.mem_cons_self ..,v,List.mem_cons_of_mem _ m,q,
      by have := member (f b) m;rw [duos];omega⟩

private theorem rowPair {G : Box d → Box d → Nat} {b c : Box d} (m : b ∈ L) (n : c ∈ L)
    (diag : G b b = 0)
    (e : G b c ≠ 0) (f : Box d → Nat) :
    f b + f c ≤ total L f := by
  have u : b ≠ c := by intro h;subst c; contradiction
  induction L with
  | nil => contradiction
  | cons v A ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl|m1
    · have := member f (List.mem_of_ne_of_mem (Ne.symm u) n);omega
    rcases List.mem_cons.mp n with rfl|n1
    · have := member f m1;omega
    have := ih m1 n1;omega

theorem tripodGeneral {G : Box d → Box d → Nat}
    (sym : ∀ b c, G b c = G c b) (bit : ∀ b c, G b c ≤ 1)
    (active : ∀ {b c}, G b c ≠ 0 → live b c)
    {k : Nat} {p : Box d → Box d → Nat} (price : TrianglePrice L k p)
    (z : ∀ b ∈ L, G b b = 0)
    (evenRows : ∀ b ∈ L, total L (G b) % 2 = 0)
    (three : duos L (G) = 3) : k ≤ duos L fun b c => p b c * G b c := by
  induction L with
  | nil => contradiction
  | cons b A ih =>
    have sub : ∀ a ∈ A, a ∈ b::A := fun _ m => List.mem_cons_of_mem _ m
    have v : b ∈ b::A := List.mem_cons_self ..
    have q := evenRows b v
    rw [total_cons,z b v] at q
    rw [duos] at three
    have row (c) (n : c ∈ A) := evenRows c (sub c n)
    simp only [total_cons] at row
    have diag (c) (n : c ∈ A) := z c (sub c n)
    by_cases t : total A (G b) = 0
    · have e (c) (n : c ∈ A) : total A (G c) % 2 = 0 := by
        have w := row c n
        have := member (G b) n
        rw [sym c b] at w;omega
      have f : TrianglePrice A k p :=
        ⟨price.1,fun i m j n a u => price.2 i (sub i m) j (sub j n) a (sub a u)⟩
      have y := ih f diag e (by omega)
      rw [duos]
      omega
    have s : duos A (G) = 1 := by omega
    let F := fun c a => p c a * G c a
    obtain ⟨c,m,a,n,g,r⟩ := onePair (f:=F) (G:=G) (L:=A) (by omega)
    have endPt {i j} (mi : i ∈ A) (mj : j ∈ A) (w : G i j ≠ 0) :
        G b i = 1 := by
      have u := rowBudget sym mi (diag i mi)
      have v := member (G i) mj
      have w' := row i mi
      rw [sym i b] at w'
      have l := bit b i
      omega
    have gc := endPt m n g
    have ga := endPt n m (by rw [sym];exact g)
    have nc : b ≠ c := fun e => by rw [←e,z b v] at gc;contradiction
    have na : b ≠ a := fun e => by rw [←e,z b v] at ga;contradiction
    have ca : c ≠ a := fun e => by rw [←e,diag c m] at g;contradiction
    have y := price.2 b v c (sub c m) a (sub a n) nc na ca
      (active (by omega)) (active (by omega)) (active g)
    have aux := rowPair m n (diag c m) g (F b)
    have g' : G c a = 1 := by have := bit c a;omega
    change k ≤ duos (b::A) F
    rw [duos]
    rw [show F c a = p c a by simp [F,g']] at r
    rw [show F b c = p b c by simp [F,gc],show F b a = p b a by simp [F,ga]] at aux
    omega

theorem tripod {k : Nat} {p : Box d → Box d → Nat} (price : TrianglePrice L k p)
    (z : ∀ b ∈ L, lit x b b = 0)
    (evenRows : ∀ b ∈ L, total L (lit x b) % 2 = 0)
    (three : duos L (lit x) = 3) : k ≤ Paid p L x := by
  exact tripodGeneral (litSwap x) (fun b c => by unfold lit;omega)
    (fun {b c} a => Classical.byContradiction (fun y => a (vanished y x))) price z evenRows three

end Ternary.DawnCut
