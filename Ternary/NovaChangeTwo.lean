import Ternary.NovaChange
import Ternary.MintWindow
import Ternary.Wall

/-! Ordinary singleton sides are impossible at local price and a
one-unit gap once the covered-bit recurrence is available. -/
namespace Ternary.NovaChangeTwo
open Lower Chart DawnMix CometCore HaloAxis
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem joinBox (a : Box d) (p : Point (d+1)) (i : Fin (d+1)) (s : Side) :
    hit (extendAt a i s) p = s.hit (axis p i) * hit a (shrink p i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change a.1.hit p.1 * hit (extendAt a.2 j s) p.2 =
        s.hit (axis p.2 j) * (a.1.hit p.1 * hit a.2 (shrink p.2 j))
      rw [ih a.2 p.2 j,Nat.mul_left_comm]

private theorem singleton (s : Side) (e : 2-size s=1) :
    ∃ v, s=.one v := by
  cases s with | one v | omitOne v => revert v;decide

private theorem selected (A : List (Box (d+1))) (i : Fin (d+1)) :
    let B := A.filter (fun b => decide (flag i b=1))
    B.length=total A (flag i) ∧ B.map (fun b => shrink b i)=HaloLiftAxis.singles A i := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons b L ih =>
    have r : flag i b = 0 ∨ flag i b = 1 := by
      have := Flare.sizes (axis b i);unfold flag;omega
    rcases r with e|e <;> simp [e,HaloLiftAxis.singles] at ih ⊢ <;>
      simp [ih.1,ih.2,Nat.add_comm]

theorem notTwo (h : Mixed A M) (s : A.length ≤ 14) (bad : A.length+M.length < 2^(d+1))
    (i : Fin (d+1)) : total A (HaloAxis.flag i) ≠ 2 := by
  intro n
  let f := fun b => decide (flag i b=1)
  let R := A.filter (fun b => !f b)
  have u : (A.filter f).length = 2 := (selected A i).1.trans n
  obtain ⟨a,b,e⟩ : ∃ a b, A.filter f=[a,b] := by
    generalize A.filter f=L at *
    cases L with
    | nil => contradiction
    | cons a L =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show L.length=1 by simpa using u)
      exact ⟨a,b,rfl⟩
  have perm : A.Perm (a::b::R) := by
    have t := (List.filter_append_perm f A).symm
    rw [e] at t
    exact t
  have sizeR : R.length+2=A.length := by
    have := perm.length_eq
    simp only [List.length_cons] at this;omega
  have eq (x) : hit a x+hit b x+tally R x+2*tally M x=2 := by
    have t := h x
    rw [KiteCore.tallyPerm perm] at t
    simp [tally] at t ⊢;omega
  have same (x) : hit (shrink a i) x = hit (shrink b i) x := by
    have p : (A.filter f).map (fun b => shrink b i)=HaloLiftAxis.singles A i := (selected A i).2
    rw [e] at p
    have w := HaloLiftAxis.balanced h i x
    rw [←p] at w
    simp [tally] at w
    have := hitBit (shrink a i) x;have := hitBit (shrink b i) x;omega
  have one (c) (m : c ∈ [a,b]) : flag i c = 1 := by
    rw [←e] at m
    exact of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨x,g⟩ := singleton _ (one a (by simp))
  obtain ⟨y,k⟩ := singleton _ (one b (by simp))
  by_cases z : x=y
  · have t : Mixed R (b::M) := by
      intro p
      have l : hit a p = hit b p := by rw [Kite.selectAt a p i,Kite.selectAt b p i,g,k,z,same]
      have := eq p
      simp [tally] at this ⊢;omega
    have := (Mint.unitGap t (by omega) (by simp only [List.length_cons];omega)).2
    simp only [List.length_cons] at this;omega
  have join : ∃ w, ∀ v, (Side.one x).hit v + (Side.one y).hit v=(Side.omitOne w).hit v := by
    clear g k
    revert x y;decide
  obtain ⟨w,t⟩ := join
  let c := extendAt (shrink b i) i (Side.omitOne w)
  have m : Mixed (c::R) M := by
    intro p
    have l : hit a p + hit b p = hit c p := by
      unfold c
      rw [Kite.selectAt a p i,Kite.selectAt b p i,g,k,same,←Nat.add_mul,t,joinBox]
    have := eq p
    simp [tally] at this ⊢;omega
  have := (Mint.unitGap m (by simp only [List.length_cons];omega) (by simp only [List.length_cons];omega)).2
  simp only [List.length_cons] at this;omega

theorem pairsOf
    (strict : ∀ {r : Nat} {B : List (Box (r+1))}, (∀ t, tally B t % 2 = 0) →
      13 ≤ B.length ∧ B.length ≤ 14 → ∀ i : Fin (r+1),
      3 ≤ total B (flag i) ∧ total B (flag i) < B.length →
      (∀ v, (restrictList B i v).length < B.length) →
      CometCore.weight B < (B.length+1)*2^(r+1))
    (h : Mixed A M) (s : A.length ≤ 14) (bad : A.length+M.length < 2^(d+1))
    (lo : KiteCore.Local A M) :
    ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v := by
  intro i
  apply Mint.pairs
  have k := (Mint.allChanging h s bad lo).2 i
  have y := Mint.noUnit (LimeFree.evenSingles (A:=A) (fun t => by have := h t;omega) i)
  rw [LimeProfile.singles] at y
  have u := notTwo h s bad i
  by_cases p : 3 ≤ total A (flag i)
  · have z := strict (B:=A) (fun t => by have := h t;omega) ⟨Mint.thirteen h bad,s⟩ i
      ⟨p,NovaChain.fewer i k⟩ (NovaChain.change (EmberLift.twice h) i k)
    exact False.elim (Nat.not_lt_of_ge (Lime.demand h (k:=1) (by omega)) z)
  omega

theorem allPair (b : Box d) (g : ∀ i, ∃ v, axis b i=.omitOne v) : Wall.AllPair b := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨v,t⟩ : ∃ v, b.1=.omitOne v := g 0
    rw [Wall.AllPair,t]
    exact ih b.2 (fun j => g j.succ)

theorem impossibleOf
    (strict : ∀ {r : Nat} {B : List (Box (r+1))}, (∀ t, tally B t % 2 = 0) →
      13 ≤ B.length ∧ B.length ≤ 14 → ∀ i : Fin (r+1),
      3 ≤ total B (flag i) ∧ total B (flag i) < B.length →
      (∀ v, (restrictList B i v).length < B.length) →
      CometCore.weight B < (B.length+1)*2^(r+1))
    (h : Mixed A M) (s : A.length ≤ 14) (bad : A.length+M.length < 2^(d+1))
    (lo : KiteCore.Local A M) :
    False := by
  have a := pairsOf strict h s bad lo
  have u := Mint.thirteen h bad
  have w := Wall.barrier A M (by intro z;rw [z] at u;contradiction)
    (fun b m => allPair b (fun i => a i b m)) h
  omega

end Ternary.NovaChangeTwo
