import Ternary.Marginal

/-!
# Dual tests for an arbitrary binary code of pair supports

The word at a box is the binary vector of its pair positions. A window
is tested when its star vector is orthogonal to the code. This file counts
the tests and the odd hits on a single box, using twice the indicator of
even parity in place of a signed character.
-/
namespace Ternary.SupportCode
open Lower Chart
variable {d : Nat}

abbrev Mask := Word Bool

def empty : (d : Nat) → Mask d
  | 0 => ()
  | n+1 => (false,empty n)

def pairBit : Side → Bool
  | .one _ => false
  | .omitOne _ => true

def support : {d : Nat} → Box d → Mask d
  | 0, _ => ()
  | _+1, b => (pairBit b.1,support b.2)

def add : {d : Nat} → Mask d → Mask d → Mask d
  | 0, _, _ => ()
  | _+1, x, y => (x.1 ^^ y.1,add x.2 y.2)

def inside : {d : Nat} → Mask d → Mask d → Bool
  | 0, _, _ => true
  | _+1, x, y => (!x.1 || y.1) && inside x.2 y.2

/-- The factor 2^(d - Hamming weight). -/
def factor : {d : Nat} → Mask d → Nat
  | 0, _ => 1
  | _+1, x => if x.1 then factor x.2 else 2*factor x.2

def dot : {d : Nat} → Mask d → Window d → Bool
  | 0, _, _ => false
  | _+1, x, c => (x.1 && c.1.isNone) ^^ dot x.2 c.2

structure Code (d : Nat) where
  words : List (Mask d)
  unique : words.Nodup
  base : empty d ∈ words
  closed : ∀ x ∈ words, ∀ y ∈ words, add x y ∈ words

def tests (K : Code d) (c : Window d) : Nat :=
  if K.words.all (fun x => !(dot x c)) then K.words.length else 0

def shortened (K : Code d) (b : Box d) : Nat :=
  total K.words (fun x => if inside x (support b) then 1 else 0)

def oddHit (c : Window d) (b : Box d) := vol c b % 2

theorem add_twice (x y : Mask d) : add x (add x y) = y := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [add, add]
    change (x.1 ^^ (x.1 ^^ y.1), add x.2 (add x.2 y.2)) = _
    rw [ih]
    cases x.1 <;> cases y <;> simp

theorem dot_add (x y : Mask d) (c : Window d) : dot (add x y) c = (dot x c ^^ dot y c) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [dot, add, ih]
    cases x.1 <;> cases y.1 <;> cases c.1.isNone <;> simp

theorem mapped {x : Mask d} {l : List (Mask d)} (h : l.Nodup) :
    (l.map (add x)).Nodup := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih hl⟩
    intro e
    obtain ⟨z,hz,hzy⟩ := List.mem_map.mp e
    have := congrArg (add x) hzy
    rw [add_twice,add_twice] at this
    exact hn (this ▸ hz)

private theorem shifted (K : Code d) {x : Mask d} (hx : x ∈ K.words) :
    (K.words.map (add x)).Perm K.words := by
  apply (List.perm_ext_iff_of_nodup (mapped K.unique) K.unique).mpr
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact K.closed _ hx _ hz
  · intro hy
    exact ⟨_,K.closed _ hx _ hy,add_twice x y⟩

private theorem perm_total {α : Type} {l r : List α} (h : l.Perm r) (f : α → Nat) :
    total l f = total r f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons,ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

def plus (x : Mask d) (c : Window d) : Nat := if dot x c then 0 else 2

private theorem orthogonal (K : Code d) (c : Window d) :
    total K.words (fun x => plus x c) = K.words.length + tests K c := by
  unfold tests
  split
  · next h =>
    have he := List.all_eq_true.mp h
    have et : total K.words (fun x => plus x c) = total K.words (fun _ => 2) := by
      apply Nat.le_antisymm <;> apply total_le <;> intro x hx <;>
        simp [plus, show dot x c = false by simpa using he x hx]
    rw [et,total_const]; omega
  · next h =>
    obtain ⟨x,hx,hd⟩ : ∃ x ∈ K.words, dot x c = true := by
      apply Classical.byContradiction; intro he; apply h
      exact List.all_eq_true.mpr fun y hy => by
        cases e : dot y c
        · rfl
        · exact (he ⟨_,hy,e⟩).elim
    have ht := perm_total (shifted K hx) (fun y => plus y c)
    have hmap : total K.words (fun y => plus (add x y) c) =
        total K.words (fun y => plus y c) := by
      simpa only [total,List.map_map,Function.comp_def] using ht
    have e : (fun y => plus (add x y) c + plus y c) = fun _ => 2 := by
      funext y
      unfold plus
      rw [dot_add]
      rw [hd]; cases dot y c <;> rfl
    have hsum := congrArg (total K.words) e
    rw [total_plus,total_const,hmap] at hsum
    omega

theorem odd_count (b : Box d) :
    census 1 1 (fun c => oddHit c b) = 2^d := by
  unfold oddHit
  rw [odd_box]
  change 2^pairs b * 2^(d-pairs b) = _
  rw [← Nat.pow_add,Nat.add_sub_of_le (pairs_le b)]

private theorem plus_count (x : Mask d) :
    census 1 1 (fun c => plus x c) = 4^d + 2^d * factor x := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [census, factor]
    by_cases h : x.1 = true
    · have e : (fun c : Window n => 1*plus x (none,c) +
          1*(plus x (some 0,c)+plus x (some 1,c)+plus x (some 2,c))) =
          (fun c => 2 + 2*plus x.2 c) := by
        funext c
        cases hc : dot x.2 c <;> simp [plus,dot,h,hc]
      rw [e,census_add,census_const,census_mul,ih,ite_eq_left h]
      change 2*4^n + 2*(4^n+2^n*factor x.2) = _
      rw [Nat.pow_succ,Nat.pow_succ]; grind
    · have e : (fun c : Window n => 1*plus x (none,c) +
          1*(plus x (some 0,c)+plus x (some 1,c)+plus x (some 2,c))) =
          (fun c => 4*plus x.2 c) := by
        funext c
        cases hc : dot x.2 c <;> simp [plus,dot,h,hc]
      rw [e,census_mul,ih,ite_eq_right h,Nat.pow_succ,Nat.pow_succ]
      grind

def mark (x : Mask d) (b : Box d) (c : Window d) := plus x c * oddHit c b

private theorem mark_step (x : Mask (d+1)) (b : Box (d+1)) (c : Window d) :
    1*mark x b (none,c) +
      1*(mark x b (some 0,c) + mark x b (some 1,c) + mark x b (some 2,c)) =
    if !x.1 || pairBit b.1 then 2 * mark x.2 b.2 c else 2 * oddHit c b.2 := by
  cases e : b.1 with
  | one v | omitOne v =>
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl|rfl|rfl <;>
      cases hx : x.1 <;> cases z : dot x.2 c <;>
      simp [mark,plus,oddHit,dot,vol,e,pairBit,z,hx,overlap,Side.hit] <;> omega

theorem mark_count (x : Mask d) (b : Box d) :
    census 1 1 (mark x b) = 2^d + 2^d * (if inside x (support b) then 1 else 0) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [census]
    simp only [mark_step,inside,support]
    by_cases h : (!x.1 || pairBit b.1) = true <;> simp [h,census_mul,ih,odd_count,Nat.pow_succ] <;> grind

theorem exchange (K : Code d) (f : Window d → Nat) :
    total K.words (fun x => census 1 1 (fun c => plus x c * f c)) =
      K.words.length * census 1 1 f + census 1 1 (fun c => tests K c * f c) := by
  have e (c : Window d) :
      total K.words (fun x => plus x c * f c) = K.words.length * f c + tests K c * f c := by
    simp only [Nat.mul_comm _ (f c),total_scale,orthogonal,Nat.mul_add]
  have swap (l : List (Mask d)) :
      total l (fun x => census 1 1 (fun c => plus x c * f c)) =
      census 1 1 (fun c => total l (fun x => plus x c * f c)) := by
    induction l with
    | nil => simp [census_const]
    | cons a l ih => simp only [total_cons,census_add,ih]
  rw [swap]
  simp only [e,census_add,census_mul]

theorem test_count (K : Code d) :
    census 1 1 (tests K) = 2^d * total K.words factor := by
  have e := exchange K (fun _ => 1)
  simp only [Nat.mul_one,plus_count,total_plus,total_const,total_scale,census_const] at e
  change 4^d*K.words.length + _ = K.words.length*(1*4^d) + _ at e
  rw [Nat.one_mul,Nat.mul_comm (4^d)] at e
  exact (Nat.add_left_cancel e).symm

theorem hit_count (K : Code d) (b : Box d) :
    census 1 1 (fun c => tests K c * oddHit c b) = 2^d * shortened K b := by
  have e := exchange K (fun c => oddHit c b)
  change total K.words (fun x => census 1 1 (mark x b)) = _ at e
  simp only [mark_count,odd_count,total_plus,total_const,total_scale] at e
  rw [Nat.mul_comm (2^d) K.words.length] at e
  exact (Nat.add_left_cancel e).symm

end Ternary.SupportCode
