import Ternary.BlackcapPack

/-! Generation by multiplicity and common parity, with no rejected feasible input. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider

abbrev Tile := Nat × Nat

def stamps : List Tile :=
  [(8,4564516864),(4,4312797184),(12,285282304),(2,4563403024),
   (1,4311744769),(3,285212689),(10,1114384),(5,1052929),(15,69649)]

theorem includes_stamp (w : LetterPair) : (keyOf (sheet [w]),pack (sheet [w]))∈stamps := by
  obtain ⟨a,b⟩ := w
  revert a b; decide +kernel

def collect (next : Nat → List Tile → List Nat) (s : Nat) : List Tile → List Nat
  | [] => []
  | w :: ws => (next (w.1 ^^^ s) (w :: ws)).map (Nat.add w.2) ++ collect next s ws

/-- Enumerate by size and by four incidence parities. On taking a
stamp, keep it available, to account for repetitions. -/
def tray : Nat → Nat → List Tile → List Nat
  | 0 => fun s _ => if s=0 then [0] else []
  | n+1 => collect (tray n)

def cards (n s : Nat) := tray n s stamps

theorem tray_more (n s : Nat) (w : Tile) (ws : List Tile) :
    tray (n+1) s (w::ws) =
      (tray n (w.1 ^^^ s) (w::ws)).map (Nat.add w.2) ++ tray (n+1) s ws := by
  rw [tray,collect]

theorem place_stamp {n u s : Nat} {w : Tile} {ws : List Tile}
    (hw : w∈ws) (he : u∈tray n s ws) :
    w.2+u∈tray (n+1) (w.1 ^^^ s) ws := by
  induction n generalizing s u ws with
  | zero =>
    simp only [tray] at he
    split at he
    · next e =>
      subst s
      simp only [List.mem_singleton] at he
      subst u
      induction ws with
      | nil => simp at hw
      | cons a ws step =>
        rw [tray_more,List.mem_append]
        rcases List.mem_cons.mp hw with rfl|hw
        · exact .inl (List.mem_map.mpr ⟨0,by simp [tray],rfl⟩)
        · exact .inr (step hw)
    · simp at he
  | succ n ih =>
    induction ws generalizing s u with
    | nil => simp at hw
    | cons a ws step =>
      rw [tray_more,List.mem_append]
      rcases List.mem_cons.mp hw with eq|hw
      · subst a
        exact .inl (List.mem_map.mpr ⟨u,by rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]; exact he,rfl⟩)
      rw [tray_more,List.mem_append] at he
      rcases he with he|he
      · obtain ⟨t,ht,hv⟩ := List.mem_map.mp he
        have ht' := ih (List.mem_cons.mpr (.inr hw) : w∈a::ws) ht
        rw [←Nat.xor_assoc,Nat.xor_comm w.1 a.1,Nat.xor_assoc] at ht'
        exact .inl (List.mem_map.mpr ⟨_,ht',by rw [←hv]; exact Nat.add_left_comm _ _ _⟩)
      exact .inr (step hw he)

theorem contains_sheet (l : List LetterPair) :
    pack (sheet l) ∈ cards l.length (keyOf (sheet l)) := by
  induction l with
  | nil => decide
  | cons w l ih =>
    rw [pack_push,key_push,List.length_cons]
    exact place_stamp (includes_stamp w) ih

end Ternary.Blackcap
