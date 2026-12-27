import Ternary.LyrebirdThree

/-! Transfer a lost test along every other star without reordering two deletions. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem charge_loss {x : Window d} (h : Paid L U (KiteFace.star i x))
    (e : ¬Paid (singles L i) (singles U i) x) :
    Hot L i (KiteFace.star i x) := by
  have q := LimeFree.singleTrace L i x
  have c := NovaCover.freeCount L i x
  have t := NovaCover.freeCount U i x
  unfold Paid NovaCover.mark at h e
  have v : Active.count (singles L i) x=0 := by
    split at e
    · assumption
    omega
  have a := c.trans v
  rw [a,ite_eq_left rfl] at h
  rw [v,ite_eq_left rfl] at e
  refine ⟨at_star _ _,a,?_⟩
  rw [toll_eq]
  unfold CometCore.bit at h e
  omega

theorem toll_drop (L : List (Box (d+1))) (i : Fin (d+1)) (j : Fin d) (x : Window d)
    (e : axis x j=none) :
    total L (toll (old i j) (KiteFace.star i x)) %2 =
      total (singles L i) (toll j x) %2 := by
  have g (f : Box d → Nat) : total (singles L i) f =
      total L (fun b => HaloAxis.flag i b * f (shrink b i)) := by
    induction L with
    | nil => rfl
    | cons b A ih =>
      rw [show singles (b::A) i = List.replicate (HaloAxis.flag i b) (shrink b i) ++ singles A i
        by simp [singles],total_cons,←ih]
      simp [total]
  rw [g]
  apply DawnDim.modsum
  intro b _
  unfold toll HaloAxis.flag
  rw [old_box,KiteFace.free]
  have eq := Flare.sizes (axis b i)
  by_cases r : DawnMix.size (axis b (old i j))=2
  · have pl : vol x (shrink b i)%2=0 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨t,z⟩ := mark_one (b:=shrink b i) (by unfold oddHit;omega) e
      rw [old_box] at z
      rw [z,show DawnMix.size (.one t)=1 from side_mass _] at r
      contradiction
    simp only [r,ite_true]
    rcases eq with a|a <;> rw [a] <;> omega
  simp [r]

theorem drop_hot {x : Window d} (h : Hot L (old i j) (KiteFace.star i x)) :
    Hot (singles L i) j x := by
  have e : axis x j=none := (old_window x i none j).symm.trans h.1
  exact ⟨e,(NovaCover.freeCount _ _ _).symm.trans h.2.1,
    (toll_drop L i j x e).symm.trans h.2.2⟩

theorem signal_free (h : Sends L (old i j) i) : Signal (singles L i) j := by
  obtain ⟨_,w,g,e⟩ := h
  obtain ⟨x,rfl⟩ := star_view e
  exact ⟨x,drop_hot g⟩

end Ternary.Lyrebird
