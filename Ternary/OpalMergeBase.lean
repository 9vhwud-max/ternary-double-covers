import Ternary.Nova

/-! Projecting two or three singleton occurrences gives an even tail list.
A common merger handles a pair of singleton letters, optionally after
charging one actual intersection to a mask. -/
namespace Ternary.OpalMerge
open Lower Chart DawnMix CometCore HaloAxis
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+1))}

theorem joinBox (a : Box d) (p : Point (d+1)) (i : Fin (d+1)) (s : Side) :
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

theorem singleton (s : Side) (e : 2-size s=1) :
    ∃ v, s=.one v := by
  cases s with | one v | omitOne v => revert v;decide

theorem selected (A : List (Box (d+1))) (i : Fin (d+1)) :
    let B := A.filter (fun b => decide (flag i b=1))
    B.length=total A (flag i) ∧ B.map (fun b => shrink b i)=HaloLiftAxis.singles A i := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons b L ih =>
    have r : flag i b = 0 ∨ flag i b = 1 := by
      have := Flare.sizes (axis b i);unfold flag;omega
    rcases r with e|e <;> simp [e,HaloLiftAxis.singles] at ih ⊢ <;>
      simp [ih.1,ih.2,Nat.add_comm]

/-- A price floor only for strictly fewer ordinary occurrences. -/
def Smaller {D : Nat} (L : List (Box D)) : Prop :=
  ∀ B N : List (Box D), Mixed B N → B.length < L.length → 2^D ≤ B.length+N.length

theorem smaller15 (s : A.length=15) : Smaller A := by
  intro B N h w
  exact Nova.throughFourteen _ _ _ h (by omega)

theorem obstructionOf (h : Mixed A M) (s : Smaller A)
    (bad : A.length+M.length ≤ 2^(d+1)) (i : Fin (d+1))
    (B P : List (Box (d+1))) (a : Box d) (x y : Fin 3)
    (cap : B.length+P.length+2 ≤ A.length)
    (r : ∀ t, tally A t = tally B t + 2*tally P t +
      ((Side.one x).hit (axis t i) + (Side.one y).hit (axis t i))*hit a (shrink t i)) :
    False := by
  by_cases w : x=y
  · subst y
    let c := extendAt a i (Side.one x)
    have m : Mixed B (c::(P++M)) := by
      intro t
      have e := h t
      rw [r,Nat.add_mul] at e
      change tally B t + 2*(hit c t+tally (P++M) t) = 2
      unfold c
      rw [joinBox,Cycle.count_join];omega
    have := s _ _ m (by omega)
    simp only [List.length_cons,List.length_append] at this;omega
  obtain ⟨z,u⟩ : ∃ z, ∀ v, (Side.one x).hit v+(Side.one y).hit v=(Side.omitOne z).hit v := by
    clear r
    revert x y;decide
  let c := extendAt a i (Side.omitOne z)
  have m : Mixed (c::B) (P++M) := by
    intro t
    have e := h t
    rw [r,u] at e
    change hit c t+tally B t + 2*tally (P++M) t = 2
    unfold c
    rw [joinBox,Cycle.count_join];omega
  have := s _ _ m (by simp only [List.length_cons];omega)
  simp only [List.length_cons,List.length_append] at this;omega

theorem notTwoOf (h : Mixed A M) (s : Smaller A) (bad : A.length+M.length ≤ 2^(d+1))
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
  refine obstructionOf h s bad i R [] (shrink b i) x y (by simp;omega) ?_
  intro t
  rw [KiteCore.tallyPerm perm]
  change hit a t + (hit b t + tally R t) = _
  rw [Kite.selectAt a t i,Kite.selectAt b t i,g,k,same,Nat.add_mul]
  have z : tally ([] : List (Box (d+1))) t = 0 := rfl
  omega

theorem meet (a b : Box (d+1)) : ∃ P : List (Box (d+1)), P.length ≤ 1 ∧
    ∀ t, tally P t = hit a t * hit b t := by
  by_cases w : CometInd.live a b
  · obtain ⟨c,e⟩ := CometInd.meet w
    exact ⟨[c],by simp,fun t => by simp [tally];exact congrFun e.symm t⟩
  exact ⟨[],by simp,fun t => Classical.byContradiction fun n =>
    w ⟨t,Ne.symm n⟩⟩

theorem obstruction (h : Mixed A M) (s : A.length=15)
    (bad : A.length+M.length < 2^(d+1)) (i : Fin (d+1))
    (B P : List (Box (d+1))) (a : Box d) (x y : Fin 3)
    (cap : B.length+P.length+2 ≤ A.length)
    (r : ∀ t, tally A t = tally B t + 2*tally P t +
      ((Side.one x).hit (axis t i) + (Side.one y).hit (axis t i))*hit a (shrink t i)) :
    False :=
  obstructionOf h (smaller15 s) (Nat.le_of_lt bad) i B P a x y cap r

theorem notTwo (h : Mixed A M) (s : A.length=15) (bad : A.length+M.length < 2^(d+1))
    (i : Fin (d+1)) : total A (HaloAxis.flag i) ≠ 2 :=
  notTwoOf h (smaller15 s) (Nat.le_of_lt bad) i

end Ternary.OpalMerge
