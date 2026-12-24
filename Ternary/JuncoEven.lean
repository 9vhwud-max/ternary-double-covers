import Ternary.JuncoBalance

/-! No deficient alternate class can be hidden among the normal cuts. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}
variable {z : W}

theorem Frame.losses (r : Frame I L j a z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hk : k ∈ I.erase j) :
    size (part L j b) k (z k) + size (part L j c) k (z k) = 2 := by
  have u := r.cen k hk
  rw [size,part_cut] at u
  have p := cutsum (part L k (z k)) j ab ac bc
  have v (t : Z) : size (part L j t) k (z k) = size (part L k (z k)) j t := by
    simp only [size,part,List.filter_filter,Bool.and_comm]
  rw [v b,v c,p,u]

theorem Frame.balanced (r : Frame I L j a z) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      size L j b = (I.erase j).length ∧ size L j c = (I.erase j).length := by
  obtain ⟨b,c,ab,ac,bc,ord⟩ : ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ size L j b ≤ size L j c := by
    obtain ⟨b,c,u,v,w⟩ := twoOthers a
    rcases Nat.le_total (size L j b) (size L j c) with p|p
    · exact ⟨b,c,u.symm,v.symm,w,p⟩
    · exact ⟨c,b,v.symm,u.symm,w.symm,p⟩
  have h := r.cen.cheap r.norm (r.h.slice r.d r.hj a) (r.d.erase _) r.n (r.gc _ r.hj _)
  have s := (cutsum L j ab ac bc).trans r.norm.2.1
  refine ⟨b,c,ab,ac,bc,equilibrium r.n (r.wide b) ord s
    (h.loss (r.d.erase _) ab) (h.loss (r.d.erase _) ac) (fun _ => r.losses ab ac bc) ?_⟩
  intro k hk
  have x := loss_balance L j k b (z k)
  have y := loss_balance L j k c (z k)
  have w := r.losses ab ac bc hk
  have := r.n
  by_cases u : 2 ≤ size (cut L k (z k)) j b
  · have g := r.alternate hk ab ac bc u (by omega)
    have := g.2.2.1;omega
  · omega

theorem Frame.normal_cut (r : Frame I L j a z) (hk : k ∈ I.erase j) :
    Normal (I.erase k) (cut L k (z k)) ∧ size (cut L k (z k)) j a = 2 := by
  obtain ⟨b,c,ab,ac,bc,x,y⟩ := r.balanced
  have := r.losses ab ac bc hk
  have := loss_balance L j k b (z k)
  have := loss_balance L j k c (z k)
  have := r.n
  have v := r.alternate hk ab ac bc (by omega) (by omega)
  exact ⟨v.1,v.2.1⟩

theorem Frame.star (r : Frame I L j a z) : Star I L j := by
  intro i hi ij
  have n := r.n;rw [List.length_erase_of_mem r.hj] at n
  obtain ⟨k,hk,ne⟩ := beyond r.d [i,j] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  have v := (r.normal_cut (erase_in ne.2 hk)).1
  exact ((Shape.complete (.inl v)) j (erase_in (Ne.symm ne.2) r.hj)
    i (erase_in (Ne.symm ne.1) hi) ij).lift

end Ternary.Junco
