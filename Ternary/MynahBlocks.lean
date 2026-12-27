import Ternary.MynahSix

/-! Two colours always have even sum and each has distinct projections. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {u v w : Fin 3}

theorem two_blocks (p : FlareCut.Balanced L) (a : Paired L i) (e : u≠v) :
    FlareCut.Balanced (block L i u++block L i v) := by
  have z : ∀ u v : Fin 3, u≠v → ∃ w, ∀ r : Fin 3, (Side.omitOne r).hit w =
      (if r=u then 1 else 0)+(if r=v then 1 else 0) := by decide +kernel
  obtain ⟨w,hw⟩ := z u v e
  intro x
  have t := LimeProfile.fixed p i w x
  change total (restrictList L i w) (fun b => hit b x)%2=0 at t
  have g (B C : List (Box d)) : tally (B++C) x =
      total B (fun b => hit b x) + total C (fun b => hit b x) := by simp [tally,total]
  rw [restrict_total] at t
  rw [g,block,block,bucketSum,bucketSum,←total_plus]
  have k : ∀ b∈L, (axis b i).hit w * hit (shrink b i) x =
      (if axis b i=.omitOne u then hit (shrink b i) x else 0)+
      (if axis b i=.omitOne v then hit (shrink b i) x else 0) := by
    intro b hb
    obtain ⟨r,f⟩ := a b hb
    rw [f,hw,Nat.add_mul]
    simp only [Side.omitOne.injEq]; split <;> split <;> simp
  have f {α : Type} {T : List α} {s t : α → Nat} (m : ∀ b∈T, s b=t b) :
      total T s=total T t :=
    Nat.le_antisymm (total_le _ _ _ (fun b h => Nat.le_of_eq (m b h))) (total_le _ _ _ (fun b h => Nat.le_of_eq (m b h).symm))
  rw [f k] at t
  exact t

theorem distinct (p : FlareCut.Balanced L) (n : L.length≤6)
    (q : Big L i) (h : Signal L i) (v : Fin 3) : (block L i v).Nodup := by
  obtain ⟨w,z⟩ := h
  obtain ⟨x,rfl⟩ := star_view z.1
  have g := odd_colour p z v
  change Active.count (block L i v) x%2=1 at g
  obtain ⟨b,c,r⟩ := two_entries (block_two n q v)
  rw [r] at g ⊢
  have e : b≠c := by
    rintro rfl
    unfold Active.count at g
    simp only [total_cons] at g
    change (_+(_+0))%2=1 at g
    omega
  simp [e]

end Ternary.Mynah
