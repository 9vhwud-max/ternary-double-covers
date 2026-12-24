import Ternary.VioletFrame

/-! Symmetries of the frame and recovery of the rank. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

theorem Six.sum {s a b c i j : I} (z : Six s a b c i j) (g : I → Nat) :
    sumI g = g s + g a + g b + g c + g i + g j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := z
  have p : g = fun t => g s*(if t=s then 1 else 0) + g a*(if t=a then 1 else 0) +
      g b*(if t=b then 1 else 0) + g c*(if t=c then 1 else 0) +
      g i*(if t=i then 1 else 0) + g j*(if t=j then 1 else 0) := by
    funext t
    rcases all t with rfl|rfl|rfl|rfl|rfl|rfl <;> grind
  have := congrArg sumI p
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using this

theorem Six.mass {s a b c i j : I} (z : Six s a b c i j) (x : Box 6) :
    pairs x = bit x s+bit x a+bit x b+bit x c+bit x i+bit x j := by
  rw [← sumI_pairs,z.sum]; rfl

variable {L : List (Box 6)} {s a b c i j : I} {u : Letter}

theorem Frame.ab (p : Frame L s u a b c i j) : Frame L s u b a c i j := by
  refine ⟨?_,fun g => p.cost (fun a b c i j => g b a c i j)⟩
  obtain ⟨vsa,vsb,vsc,vsi,vsj,vab,vac,vai,vaj,vbc,vbi,vbj,vci,vcj,vij,full⟩ := p.sep
  refine ⟨vsb,vsa,vsc,vsi,vsj,vab.symm,vbc,vbi,vbj,vac,vai,vaj,vci,vcj,vij,?_⟩
  intro k0
  rcases full k0 with h|h|h|h|h|h <;> simp [h]

theorem Frame.ij (p : Frame L s u a b c i j) : Frame L s u a b c j i := by
  refine ⟨?_,?_⟩
  · obtain ⟨vsa,vsb,vsc,vsi,vsj,vab,vac,vai,vaj,vbc,vbi,vbj,vci,vcj,vij,full⟩ := p.sep
    refine ⟨vsa,vsb,vsc,vsj,vsi,vab,vac,vaj,vai,vbc,vbj,vbi,vcj,vci,vij.symm,?_⟩
    intro k0
    rcases full k0 with h|h|h|h|h|h <;> simp [h]
  intro g
  have t := p.cost (fun a b c i j => g a b c j i)
  exact t.trans (by simp only [seven]; omega)

end Ternary.Violet
