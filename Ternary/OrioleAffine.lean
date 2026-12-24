import Ternary.OrioleDecode

/-! The unique affine nine-word model, after independent alphabet permutations. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}
variable {l : Nat} {w : Z → Z → W}

def word (r t : Z) : Box 4 :=
  (.omitOne r,.omitOne t,.omitOne (t+r),.omitOne (t + -r),())

def model : List (Box 4) :=
  [word 0 0,word 0 1,word 0 2,word 1 0,word 1 1,word 1 2,word 2 0,word 2 1,word 2 2]

theorem model_nodup : model.Nodup := by simp [model,word,Box,Word]

theorem model_mem (b : Box 4) (hb : b ∈ model) : ∃ r t, b = word r t := by
  simp only [model,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,rfl⟩
  · exact ⟨0,1,rfl⟩
  · exact ⟨0,2,rfl⟩
  · exact ⟨1,0,rfl⟩
  · exact ⟨1,1,rfl⟩
  · exact ⟨1,2,rfl⟩
  · exact ⟨2,0,rfl⟩
  · exact ⟨2,1,rfl⟩
  · exact ⟨2,2,rfl⟩

theorem grid_four (o : Orthogonal [i,j,k,l] L) (d : [i,j,k,l].Nodup) (m : L.length = 9) :
    ∃ c, GoodColours [i,j,k,l] c ∧ (L.map (write c [i,j,k,l])).Perm model := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,or_false,
    not_or,List.nodup_nil,and_true] at d
  obtain ⟨⟨ij,ik,il⟩,⟨jk,jl⟩,kl⟩ := d
  obtain ⟨w,p⟩ := component_pair o (i:=i) (j:=j) (by simp) (by simp) ij
  have hk : k ∈ [i,j,k,l] := by simp
  have hl : l ∈ [i,j,k,l] := by simp
  have f := p.square hk ik jk
  have g := p.square hl il jl
  let a (x : Z) := plane (column w k) x 0
  have sur : Bij a := full_three (f.relabel.2 0)
  let c : Alphabet := fun h => if h=i then a else if h=j then id else
    if h=k then rename (column w k) else rename (column w l)
  have ci : c i = a := by simp [c]
  have cj : c j = id := by simp [c,Ne.symm ij]
  have ck : c k = rename (column w k) := by simp [c,Ne.symm ik,Ne.symm jk]
  have cl : c l = rename (column w l) := by simp [c,Ne.symm il,Ne.symm jl,Ne.symm kl]
  refine ⟨c,?_,perm_cover model_nodup ?_ (by rw [List.length_map,m];rfl)⟩
  · intro h m
    change Bij (c h)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · rw [ci];exact sur
    · rw [cj];exact ⟨fun _ _ e => e,fun v => ⟨v,rfl⟩⟩
    · rw [ck];exact f.bij
    · rw [cl];exact g.bij
  · intro b hb
    obtain ⟨v,t,rfl⟩ := model_mem b hb
    obtain ⟨r,e⟩ := sur.2 v
    refine List.mem_map.mpr ⟨w r t,p.cell r t,?_⟩
    obtain ⟨a1,a2⟩ := p.two hk hl kl f g r t
    change rename (column w k) (w r t k) = t + a r at a1
    change rename (column w l) (w r t l) = t + -a r at a2
    simp only [write,ci,cj,ck,cl,p.first,p.second,id_eq,a1,a2,e]
    rfl

end Ternary.Oriole
