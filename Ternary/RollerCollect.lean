import Ternary.RollerCover

/-! With five available templates the nonempty bound is always strict. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem collect (ht : Tags C A) :
    ∃ W, Tags W A ∧ W.length≤groups A := by
  induction A with
  | nil => exact ⟨[],by simp [Tags],Nat.zero_le _⟩
  | cons B A ih =>
    obtain ⟨W,h,t⟩ := ih (fun L hl => ht L (List.mem_cons_of_mem _ hl))
    have v : groups (B::A)=Greylag.live B+groups A := rfl
    by_cases u : B=[]
    · refine ⟨W,?_,by omega⟩
      intro L hl h0
      rcases List.mem_cons.mp hl with rfl|a
      · contradiction
      exact h _ a h0
    obtain ⟨e,_,m⟩ := ht B List.mem_cons_self u
    have b : Greylag.live B=1 := by simp [Greylag.live,u]
    refine ⟨e::W,?_,by rw [List.length_cons];omega⟩
    intro L hl h0
    rcases List.mem_cons.mp hl with rfl|a
    · exact ⟨_,List.mem_cons_self,m⟩
    obtain ⟨f,hf,hg⟩ := h L a h0
    exact ⟨f,List.mem_cons_of_mem _ hf,hg⟩

theorem strict_five (h : DawnMix.Mixed A.flatten M) (hs : Solid A)
    (ht : Tags C A) (p : C.length≤5) (n : 0<groups A) :
    2^j < A.flatten.length+M.length := by
  by_cases q : groups A≤4
  · obtain ⟨W,f,v⟩ := collect ht
    have := four_templates h hs f (by omega)
    omega
  have := five_templates h hs ht p
  omega

theorem tags_cliques (h : ∀ B∈A, AllMeet B ∧ Twice B) :
    ∃ W, Tags W A ∧ W.length≤groups A := by
  induction A with
  | nil => exact ⟨[],by simp [Tags],Nat.zero_le _⟩
  | cons B A ih =>
    obtain ⟨W,f,_⟩ := ih (fun D hd => h D (List.mem_cons_of_mem _ hd))
    obtain ⟨c,t⟩ := h B List.mem_cons_self
    obtain ⟨e,he⟩ := clique_form c t
    apply collect (C:=e::W)
    intro L hl ne
    rcases List.mem_cons.mp hl with rfl|v
    · exact ⟨e,List.mem_cons_self,he⟩
    obtain ⟨g,hg,hf⟩ := f L v ne
    exact ⟨g,List.mem_cons_of_mem _ hg,hf⟩

end Ternary.Roller
