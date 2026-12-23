import Ternary.ValeBands

/-! Reuse the three face colours for up to two real boxes in a
single bucket. Conversely, exact empty faces contribute one
colour apiece even for filled instances. -/
namespace Ternary.Vale
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
open Peak Umbra
set_option maxHeartbeats 4900000
variable {d : Nat} {A M : List (Box d)}


theorem oneLayer (h : Fills A M) (z : A.length=0) (n : M.length=2^d) :
    Sail.Palette M 1 := by
  have q (x : Window d) : 1 ≤ count M x := by
    have t := h x
    rw [List.length_eq_zero_iff.mp z] at t
    simpa [NovaCover.mark,CometCore.bit,count] using t
  let e := fun x => count M x - 1
  have l : census 1 1 e + 1*(1+3*1)^d = 2^d*M.length := by
    have a (x) : e x + 1 = count M x := Nat.sub_add_cancel (q x)
    rw [←census_const 1 1 d 1,←census_add]
    simp only [a,census_count]
  rw [n,show 1+3*1=2*2 by rfl,Nat.mul_pow] at l
  intro f t
  apply t
  intro x
  rw [←Active.Refine.Foot.Mixed.point_count]
  have y := Quartz.entry e (Active.Refine.Foot.Mixed.pointWindow x)
  dsimp only [e] at y l;omega

theorem split (M : List (Box (d+1))) (i : Fin (d+1)) (f : Box d → Nat) :
    total (singles M i) f ≤ sum3 (fun j => total (restrictList M i j) f) := by
  rw [Sail.split]
  simp only [sum3,restrict_total,←total_plus]
  apply total_le;intro b _
  rw [←Nat.add_mul,←Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold flag;cases axis b i <;> rename_i v <;> revert v <;> decide

theorem fiveLayers {A M : List (Box (d+1))} (h : Fills A M) (r : Sail.Palette M 3)
    (i : Fin (d+1)) (v : Fin 3) (e : ∀ j, j ≠ v → lengths A i j=0 ∧ lengths M i j=2^d) :
    Sail.Palette (singles M i) 5 := by
  intro f t
  have g (j) : total (restrictList M i j) f ≤ (if j=v then 3 else 1) := by
    split
    · exact Sail.face r i j f t
    next ne => exact oneLayer (fixed h i j) (e j ne).1 (e j ne).2 f t
  apply Nat.le_trans (split M i f)
  have a := g 0;have b := g 1;have c := g 2
  simp only [sum3]
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
    simp at a b c <;> omega

private theorem oneMore {A M : List (Box (d+1))} (h : Mixed A M) (i : Fin (d+1))
    {v : Fin 3} {c : Box d} (m : c ∈ bucket A i (.omitOne v)) {j : Fin 3} (a : j ≠ v) :
    Sail.Single (c :: restrictList M i j) := by
  obtain ⟨b,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,y⟩ := List.mem_filter.mp u
  have eq := of_decide_eq_true y
  have w : shrink b i ∈ restrictList A i j :=
    List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨l,by simp [eq,Side.hit,a]⟩,rfl⟩
  intro x
  have e : hit (shrink b i) x ≤ tally (restrictList A i j) x :=
    CometInd.member (fun z => hit z x) w
  have q := sliceMixed h i j x
  have := CometCore.hitBit (shrink b i) x
  change hit (shrink b i) x + tally (restrictList M i j) x ≤ 1
  omega

theorem reuse {A M : List (Box (d+1))} (h : Mixed A M)
    (i : Fin (d+1)) (v : Fin 3) (k : (hue A i v).length ≤ 2) :
    Sail.Palette (singles M i ++ bucket A i (.omitOne v)) 3 := by
  intro f t
  let B := bucket A i (.omitOne v)
  have l : total (singles M i ++ B) f = total (singles M i) f + total B f := by
    simp [total]
  rw [l]
  by_cases z : total B f=0
  · rw [z,Nat.add_zero];exact Sail.free (Sail.one h) i f t
  obtain ⟨c,m,nz⟩ := CometInd.witness z
  have g (j) : total (restrictList M i j) f ≤ (if j=v then 1 else 0) := by
    split
    · exact Sail.face (Sail.one h) i j f t
    next a =>
      have y := t _ (oneMore h i m a)
      rw [total_cons] at y;omega
  have y : total (singles M i) f ≤ 1 := by
    apply Nat.le_trans (split M i f)
    have a := g 0;have b := g 1;have u := g 2
    simp only [sum3]
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      simp at a b u <;> omega
  have x : total B f ≤ total B (fun _=>1) := by
    apply total_le;intro b _
    have r := t [b] (by intro p;change hit b p+0≤1;have := CometCore.hitBit b p;omega)
    simpa using r
  rw [total_const,Nat.one_mul] at x
  have e : B.length ≤ 2 := by unfold B;rw [LimeFree.hueSize];exact k
  omega

end Ternary.Vale
