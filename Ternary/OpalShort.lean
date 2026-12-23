import Ternary.Opal

/-! At minimal ordinary size even a fixed-letter child of length two
allows a reduction, including when both participating sides are pairs. -/
namespace Ternary.OpalShort
open Lower Chart DawnMix CometCore HaloAxis OpalMerge
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+1))}

theorem smaller16 (s : A.length=16) : Smaller A := by
  intro B N h w
  exact Opal.throughFifteen _ _ _ h (by omega)

theorem notTwo (h : Mixed A M) (s : A.length=16) (bad : A.length+M.length < 2^(d+1))
    (i : Fin (d+1)) : total A (HaloAxis.flag i) ≠ 2 :=
  notTwoOf h (smaller16 s) (Nat.le_of_lt bad) i

theorem three (h : Mixed A M) (s : A.length=16) (bad : A.length+M.length < 2^(d+1))
    (i : Fin (d+1)) (u : total A (HaloAxis.flag i)=3) :
    ∀ v, KiteCore.amount A i v = 1 :=
  threeOf h (smaller16 s) (Nat.le_of_lt bad) i u

private theorem residual (r t : Side) (v : Fin 3) (a : r.hit v=1) (b : t.hit v=1) :
    r=t ∨ ∃ z : Side, ∀ j, r.hit j+t.hit j=2*(Side.one v).hit j+z.hit j := by
  have e : r=t ∨ (∀ j, r.hit j+t.hit j=2*(Side.one v).hit j+(Side.omitOne v).hit j) ∨
      ∃ w : Fin 3, ∀ j, r.hit j+t.hit j=2*(Side.one v).hit j+(Side.one w).hit j := by
    cases r with | one i | omitOne i => cases t with
    | one j | omitOne j => revert i j v;decide
  rcases e with z|z|⟨w,z⟩
  · exact Or.inl z
  · exact Or.inr ⟨_,z⟩
  · exact Or.inr ⟨_,z⟩

theorem doubleOf (h : Mixed A M) (lo : Smaller A) (bad : A.length+M.length < 2^(d+1))
    (i : Fin (d+1)) (v : Fin 3) : (restrictList A i v).length ≠ 2 := by
  intro m
  let f := fun a : Box (d+1) => decide ((axis a i).hit v=1)
  let R := A.filter (fun a => !f a)
  have t : restrictList A i v=(A.filter f).map (fun a => shrink a i) := rfl
  rw [t,List.length_map] at m
  obtain ⟨a,b,e⟩ : ∃ a b, A.filter f=[a,b] := by
    generalize A.filter f=L at m ⊢
    cases L with
    | nil => contradiction
    | cons a L =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show L.length=1 by simpa using m)
      exact ⟨a,b,rfl⟩
  have r : A.Perm (a::b::R) := by
    have y := (List.filter_append_perm f A).symm
    rw [e] at y
    exact y
  have s := r.length_eq
  simp only [List.length_cons] at s
  have k (c) (u : c ∈ [a,b]) : (axis c i).hit v = 1 := by
    rw [←e] at u
    exact of_decide_eq_true (List.mem_filter.mp u).2
  have tail (x) : hit (shrink a i) x = hit (shrink b i) x := by
    have y := LimeProfile.fixed (A:=A) (fun z => by have := h z;omega) i v x
    rw [t,e] at y
    simp [tally] at y
    have := hitBit (shrink a i) x;have := hitBit (shrink b i) x
    omega
  have eq (x) : tally R x + 2*tally M x +
      ((axis a i).hit (axis x i)+(axis b i).hit (axis x i))*hit (shrink b i) (shrink x i) = 2 := by
    have y := h x
    rw [KiteCore.tallyPerm r] at y
    change hit a x + (hit b x + tally R x) + 2*tally M x = 2 at y
    rw [Kite.selectAt a x i,Kite.selectAt b x i,tail] at y
    rw [Nat.add_mul];omega
  rcases residual _ _ v (k a (by simp)) (k b (by simp)) with g|⟨z,g⟩
  · have w : Mixed R (b::M) := by
      intro x
      have y := eq x
      rw [g,Nat.add_mul] at y
      change tally R x + 2*(hit b x + tally M x) = 2
      rw [Kite.selectAt b x i];omega
    have := lo _ _ w (by omega)
    simp only [List.length_cons] at this;omega
  let B := extendAt (shrink b i) i z
  let C := extendAt (shrink b i) i (Side.one v)
  have w : Mixed (B::R) (C::M) := by
    intro x
    have y := eq x
    rw [g,Nat.add_mul,Nat.mul_assoc] at y
    change hit B x + tally R x + 2*(hit C x + tally M x) = 2
    unfold B C
    rw [joinBox,joinBox];omega
  have := lo _ _ w (by simp only [List.length_cons];omega)
  simp only [List.length_cons] at this;omega

theorem double (h : Mixed A M) (s : A.length=16) (bad : A.length+M.length < 2^(d+1))
    (i : Fin (d+1)) (v : Fin 3) : (restrictList A i v).length ≠ 2 :=
  doubleOf h (smaller16 s) bad i v

theorem two (h : Mixed A M) (s : A.length=16) (bad : A.length+M.length < 2^(d+1))
    (i : Fin (d+1)) (v : Fin 3) (_a : 0 < KiteCore.amount A i v)
    (m : (restrictList A i v).length=2) : False :=
  double h s bad i v m

end Ternary.OpalShort
