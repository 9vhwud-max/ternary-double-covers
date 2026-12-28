import Ternary.SeriemaMask

/-! A tip through an outside row forces that row mask to miss its column. -/
namespace Ternary.Seriema
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem erase_cell (h : Double L) (d : Slot L true s t j u) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (n : Tip s t j a b u y l r x)
    (q : ht x t o=1) :
    cell L s t j u o y (tone a b l r (Tinamou.chosen s t j u o))=0 := by
  have k : tone a b l r (wing s t j u) x≠0 := by
    simp [tone,shade,wing,Wing,n.ax,n.bx,n.sx,n.high,n.bt]
  have a₀ := wing_uniform h d e p k
  apply vacant_at h d e p n.sx q n.jx
  · refine ⟨a₀.1,?_⟩
    intro t₀ pt g
    obtain ⟨i,j',m,wt⟩ := tint g
    have sp : Spread s t j u o t₀ := by simpa [Tinamou.chosen] using m
    have ⟨sx,_,bj,rx⟩ := sp
    have q' : tone a b l r (wing s t j u) t₀≠0 := by
      simp [tone,shade,wing,Wing,i,j',sx,rx,bj]
    exact ⟨by rw [wt]; simp [Tinamou.chosen,sp],(a₀.2 t₀ pt q').2⟩
  simp [tone,shade,Tinamou.chosen,Spread,n.bj]

theorem row_omission (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x : Box 6} (p : x∈L)
    (n : Tip s t j a b u y l r x) (q : ht x t o=1)
    {X : Box 6} (g : X∈L) (k : Spread s t j u o X)
    (la : notch X a=l) (rb : notch X b=r) :
    ht X j y=0 := by
  rcases hit_cases X j y with j₀|j₀
  · exact j₀
  have z := term_cell g k.1 k.2.1 j₀ (tone a b l r (Tinamou.chosen s t j u o))
  rw [erase_cell h d e p n q] at z
  simp [tone,shade,la,rb,Tinamou.chosen,k] at z

end Ternary.Seriema
