import Ternary.Lime

/-! Hereditary pure tricolour axes and a reduction at two singleton sides. -/
namespace Ternary.MintPure
open Lower Chart DawnMix CometCore HaloAxis
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+1))}

def Clean {D : Nat} (A : List (Box D)) :=
  ∀ i, (∀ v, ∃ b ∈ A, axis b i = .omitOne v) →
    ∀ b ∈ A, ∃ v, axis b i = .omitOne v

private theorem lift (i : Fin (d+1)) (j : Fin d) :
    ∃ k : Fin (d+1), ∀ b : Box (d+1), axis (shrink b i) j = axis b k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨j.succ,fun _ => rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ j =>
        obtain ⟨k,e⟩ := ih i j
        exact ⟨k.succ,fun b => e b.2⟩

theorem child (c : Clean A) (i : Fin (d+1)) (v : Fin 3) :
    Clean (restrictList A i v) := by
  intro j t
  obtain ⟨k,w⟩ := lift i j
  have u (x) : ∃ b ∈ A, axis b k = .omitOne x := by
    obtain ⟨b,m,e⟩ := t x
    obtain ⟨a,l,rfl⟩ := List.mem_map.mp m
    exact ⟨a,(List.mem_filter.mp l).1,(w a).symm.trans e⟩
  intro b m
  obtain ⟨a,l,rfl⟩ := List.mem_map.mp m
  rw [w]
  exact c k u a (List.mem_filter.mp l).1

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

theorem notTwo (h : Mixed A M) (s : A.length = 12) (bad : A.length+M.length < 2^(d+1))
    (lo : ∀ B N : List (Box (d+1)), Mixed B N → B.length ≤ 11 → 2^(d+1) ≤ B.length+N.length)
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
  have sizeR : R.length=10 := by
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
    have := lo _ _ t (by omega)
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
  have := lo _ _ m (by simp [sizeR])
  simp only [List.length_cons] at this;omega

end Ternary.MintPure
