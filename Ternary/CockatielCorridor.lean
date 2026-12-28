import Ternary.CockatielTickets

/-! Lower as well as upper bounds from the same marked-plane pair. -/
namespace Ternary.Cockatiel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

set_option synthInstance.maxSize 8192 in
theorem box_gate : ∀ S T J U V : Fin 2, ∀ r : Fin 4,
    (U.val=1 → r.val=0 → T.val=1 ∧ J.val=1) →
    (V.val=1 → r.val=0 → S.val=1 ∧ J.val=1) →
    (U.val=1 → r.val=1 → T.val=0 ∧ J.val=0) →
    (V.val=1 → r.val=1 → S.val=0 ∧ J.val=0) →
    (U.val=1 → V.val=1 → r.val=1 → False) →
    let k := S.val+T.val+J.val+r.val
    let y := U.val*Kestrel.mark r 1+V.val*Kestrel.mark r 1
    y≤plane k r J ∧
    plane k r J+Caracara.has 1 S k+Caracara.has 1 T k+mark2 2 S T k≤
      y+(if J.val=0 ∧ U.val=0 ∧ V.val=0 then 1 else 0) := by decide +kernel

theorem eligible (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) {x : Box 6} (p : x∈L) :
    rearCut s t j u 1 x+rearCut t s j v 1 x≤plane (pairs x) (back s t j x) (bit x j) ∧
    plane (pairs x) (back s t j x) (bit x j)+Chough.bar s 1 x+Chough.bar t 1 x+
       bothAt s t 2 x≤rearCut s t j u 1 x+rearCut t s j v 1 x+spare s t j u v x := by
  have z := Palmchat.switch (Motacilla.rear_cycle f.sep)
  have rev : back t s j x=back s t j x := by unfold back front; omega
  have y : pairs x=bit x s+bit x t+bit x j+back s t j x := by
    have := z.mass x
    rw [J_back f]; omega
  have a₀ := J_shape (show Kestrel.Slot L true s t j u from ⟨a,b,c,f⟩) p
  have a₁ := J_shape (show Kestrel.Slot L true t s j v from ⟨d,e,i,g⟩) p
  simp only [rev] at a₁
  have m₀ (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  have n (i : I) (l : Letter) : ht x i l<2 := by have := hit_cases x i l; omega
  simp only [rearCut,rk,Lapland.spare,bothAt,Chough.bar,rev,y]
  exact box_gate ⟨_,m₀ s⟩ ⟨_,m₀ t⟩ ⟨_,m₀ j⟩ ⟨_,n s u⟩ ⟨_,n t v⟩
      ⟨_,Nat.lt_succ_of_le (back_cap z x)⟩
      (fun p => (a₀ p).1) (fun p => (a₁ p).1)
      (fun p q => (a₀ p).2 (Or.inl q)) (fun p q => (a₁ p).2 (Or.inl q))
      (no_overlap h m f g.minimum (Or.inl rfl) p)

theorem corridor (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) :
    6≤Xi L a+Xi L b+Xi L c+span L s a b c+span L t a b c ∧
    C L 1+span L s a b c+span L t a b c+Xij L s t≤8+Xi L j := by
  have l : total L (rearCut s t j u 1)+total L (rearCut t s j v 1)≤loadQ L s t j := by
    rw [←total_plus]
    unfold loadQ
    apply total_le; intro x p; exact (eligible h m f g p).1
  have r : loadQ L s t j+Xi L s+Xi L t+Xij L s t≤
      total L (rearCut s t j u 1)+total L (rearCut t s j v 1)+total L (spare s t j u v) := by
    rw [←edge_eq L (reorder f.sep).1,←one_deg,←one_deg]
    simp only [loadQ,nPair,Thornbill.edge,←total_plus]
    apply total_le; intro x p; exact (eligible h m f g p).2
  rw [one_three f,one_three g,ledger L f] at l r
  have := spare_two h m f g
  have y := (readout L (reorder f.sep)).2.2
  unfold head at y
  omega

end Ternary.Cockatiel
