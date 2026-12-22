import Ternary.Mint

/-! Each omitted-letter class has at least three occurrences on a
full all-pair list under the local price inequalities. -/
namespace Ternary.NovaDistance
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteFace SupportCode Beacon
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2700000
variable {d : Nat} {A M : List (Box (d+1))}

theorem meet {b c : Box d} (p : ∀ i, ∃ v, axis b i=.omitOne v)
    (q : ∀ i, ∃ v, axis c i=.omitOne v) : ∃ x, hit b x=1 ∧ hit c x=1 := by
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ n ih =>
    obtain ⟨v,t⟩ := p 0
    obtain ⟨w,z⟩ := q 0
    change b.1=.omitOne v at t
    change c.1=.omitOne w at z
    have letters : ∀ l m : Fin 3, ∃ u, (Side.omitOne l).hit u = 1 ∧
        (Side.omitOne m).hit u = 1 := by decide
    obtain ⟨u,a,r⟩ := letters v w
    obtain ⟨x,y,k⟩ := ih (b:=b.2) (c:=c.2) (fun i => p i.succ) (fun i => q i.succ)
    exact ⟨(u,x),by simp [hit,t,z,a,r,y,k]⟩

private theorem tail {b : Box (d+1)} {x : Point (d+1)} (i : Fin (d+1)) (k : hit b x=1) :
    hit (shrink b i) (shrink x i)=1 := by
  rw [Kite.selectAt b x i] at k
  rcases hitBit (shrink b i) (shrink x i) with e|e
  · simp [e] at k
  exact e

theorem width (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length+M.length < 2^(d+1))
    (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v) (i : Fin (d+1)) (v : Fin 3) :
    3 ≤ (hue A i v).length := by
  obtain ⟨l,r⟩ := KiteFace.width lo h bad i (a i) v
  by_cases t : (hue A i v).length=2
  · obtain ⟨b,c,e⟩ : ∃ b c, hue A i v=[b,c] := by
      generalize hue A i v = U at *
      cases U with
      | nil => contradiction
      | cons b U =>
        obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show U.length=1 by simpa using t)
        exact ⟨b,c,rfl⟩
    have mb : b ∈ A := (List.mem_filter.mp (show b ∈ hue A i v by simp [e])).1
    have mc : c ∈ A := (List.mem_filter.mp (show c ∈ hue A i v by simp [e])).1
    obtain ⟨x,y,z⟩ := meet (b:=b) (c:=c) (fun j => a j b mb) (fun j => a j c mc)
    have w := r t (Foot.Mixed.pointWindow (shrink x i))
    rw [e] at w
    change count [shrink b i,shrink c i] (Foot.Mixed.pointWindow (shrink x i)) ≤ 1 at w
    rw [Foot.Mixed.point_count] at w
    simp [tally,tail i y,tail i z] at w
  omega

def delta (i : Fin d) (b c : Box d) := if axis b i = axis c i then 0 else 1

private theorem fixed (L : List (Box (d+1))) (b : Box (d+1)) (i : Fin (d+1))
    (v : Fin 3) (e : axis b i=.omitOne v) :
    total L (delta i b) + (hue L i v).length = L.length := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    by_cases h : axis c i=.omitOne v <;>
      simp [delta,hue,e,h,Ne.symm] at ih ⊢ <;> omega

theorem tallies (i : Fin (d+1)) (p : ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    sum3 (fun v => (hue A i v).length) = A.length := by
  have t := divide i p (fun _ => 1)
  simp only [total_const,Nat.one_mul] at t
  exact t.symm

theorem cross (i : Fin (d+1)) (p : ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    let m := fun v => (hue A i v).length
    duos A (delta i) = m 0*m 1 + m 0*m 2 + m 1*m 2 := by
  induction A with
  | nil => rfl
  | cons b L ih =>
    have a := fun c m => p c (List.mem_cons_of_mem b m)
    specialize ih a
    obtain ⟨v,e⟩ := p b List.mem_cons_self
    have k := tallies i a
    have q := fixed L b i v e
    have t (w) : (hue (b::L) i w).length =
        (hue L i w).length + (if v=w then 1 else 0) := by
      by_cases u : v=w
      · subst w;simp [hue,e]
      simp [hue,e,u]
    dsimp only [sum3] at k
    dsimp only at ih ⊢
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      simp only [duos,t] <;> simp <;> grind

end Ternary.NovaDistance
