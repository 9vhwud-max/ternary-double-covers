import Ternary.BlackcapBank

/-! Reconstructing the common two-sheet view from its parity. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider

def Shared (A B : List LetterPair) := shade2 (sheet A)=shade2 (sheet B)

variable {A B : List LetterPair}

theorem sheet_append (A B : List LetterPair) (x y : Ink) :
    sheet (A++B) x y=sheet A x y+sheet B x y := by
  induction A with
  | nil => simp [sheet_zero]
  | cons w A ih => simp [sheet_cons,ih,Nat.add_assoc]

theorem Shared.halves (h : Shared A B) (x y : Ink) :
    2*joinPage (sheet A) (sheet B) x y=sheet (A++B) x y := by
  have hh := congrFun (congrFun h x) y
  simp only [shade2] at hh
  rw [sheet_append]
  unfold joinPage; omega

theorem Shared.frame (h : Shared A B) :
    Frame (joinPage (sheet A) (sheet B)) :=
  frame_of_words (l:=A++B) (u:=Prod.fst) (r:=Prod.snd) (w:=fun _ => 1) h.halves

theorem Shared.mass (h : Shared A B) :
    mass2 (joinPage (sheet A) (sheet B))=A.length+B.length := by
  have ht : area (sheet (A++B))=2*area (joinPage (sheet A) (sheet B)) := by
    rw [show sheet (A++B)=(fun x y => 2*joinPage (sheet A) (sheet B) x y) from
        funext fun x => funext fun y => (h.halves x y).symm,area_scale]
  rw [sheet_mass,List.length_append] at ht
  have := h.frame.even; omega

theorem Shared.empty (h : Shared A B) (x y : Ink)
    (e : joinPage (sheet A) (sheet B) x y=0) : shade2 (sheet A) x y=0 := by
  have hh := h.halves x y
  rw [sheet_append,e] at hh
  unfold shade2; omega

theorem Shared.rename (h : Shared A B) (s t : Order3) :
    Shared (renameWords s t A) (renameWords s t B) := by
  unfold Shared
  rw [read_relabel,read_relabel]
  exact congrArg (relabel s t) h

theorem rename_length (s t : Order3) (A : List LetterPair) :
    (renameWords s t A).length=A.length := List.length_map _

theorem renamed_card (s t : Order3) (A : List LetterPair) :
    pack (sheet (renameWords s t A)) ∈ cards A.length (keyOf (sheet (renameWords s t A))) := by
  simpa only [rename_length] using contains_sheet (renameWords s t A)

theorem renamed_restore (s t : Order3) (A : List LetterPair) (e : A.length≤8) :
    readPage (pack (sheet (renameWords s t A)))=relabel s t (sheet A) :=
  (restore _ (by rw [rename_length]; exact e)).trans (read_relabel s t A)

theorem from_audit (h : Shared A B) (m : A.length+B.length≤8)
    (test : auditPair A.length B.length=true) :
    bank (area (shade2 (sheet A))) A.length B.length ≤
      pageFee (A.length+B.length) (sheet A) (sheet B) := by
  obtain ⟨s,t,r,v,_⟩ := order_triple (sheet A) (sheet B) (fun _ _ => 0)
    (fun i j => Nat.le_trans (layer_bound _ i j) (by omega)) (fun _ _ => by decide)
  have hb := renamed_card s t B
  have eq : keyOf (sheet (renameWords s t B))=keyOf (sheet (renameWords s t A)) :=
    congrArg tag (Eq.symm (h.rename s t))
  rw [eq] at hb
  have hu := audited_pair test (key_bound _) (renamed_card s t A) hb
  rw [renamed_restore s t A (by omega),renamed_restore s t B (by omega),
    change_page,show shade2 (relabel s t (sheet A))=relabel s t (shade2 (sheet A)) from rfl,
    change_area] at hu
  exact hu r v

end Ternary.Blackcap
