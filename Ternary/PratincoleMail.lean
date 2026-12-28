import Ternary.PratincoleBudget

/-! Track loss of the last active group down a single marked test path. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def mail : {d : Nat} → List (List (Box d)) → Plan d
  | 0, _ => ()
  | _d+1, V => (Lost V, fun u => mail (descend u V))

def Lit (A : List (List (Box j))) (w : Window j) := ∃ C∈A, Active C w

theorem pass {u : Cut} {w : Window j} (h : Lit V (u,w)) :
    (u=none ∧ Lost V w) ∨ Lit (descend u V) w := by
  by_cases hp : Lit (descend u V) w
  · exact .inr hp
  obtain ⟨C,hc,ha⟩ := h
  by_cases hg : u=none → carry C w % 2=0
  · have eq := bit_crop u w hg
    unfold Active at ha
    rw [eq,mark_crop] at ha
    exact .inr ⟨crop u C,List.mem_map.mpr ⟨C,hc,rfl⟩,ha⟩
  have hu : u=none := Classical.byContradiction (fun ne => hg (fun h => False.elim (ne h)))
  subst u
  exact .inl ⟨rfl,⟨C,hc,fun hz => hg (fun _ => hz)⟩,hp⟩

theorem locate {w : Window j} (h : Lit A w) :
    route (mail A) w ∨ ∃ C∈A, total C (mark w) ≠ 0 := by
  induction j with
  | zero =>
    obtain ⟨C,hc,ha⟩ := h
    refine .inr ⟨C,hc,?_⟩
    cases C with
    | nil => simp [Active,bit] at ha
    | cons b L =>
      rw [total_cons]
      change 1+_≠0
      omega
  | succ d ih =>
    obtain ⟨u,w⟩ := w
    rw [mail,route]
    rcases pass h with hl|hl
    · exact .inl (.inl hl)
    rcases ih hl with hr|⟨D,hd,he⟩
    · exact .inl (.inr hr)
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hd
    exact .inr ⟨C,hc,by rwa [mark_crop]⟩

theorem posted (h : DawnMix.Mixed A.flatten M) (hs : Solid A)
    (hp : within A (mail A)) : 2^j+groups A ≤ A.flatten.length+M.length := by
  rw [flatten_count]
  apply dispatch hs hp
  intro w hn
  rcases mixed_filled h hs w with ⟨_,he,_⟩|hl|hm
  · cases he
  · exact (locate hl).elim id (fun h => False.elim (hn (.inl h)))
  exact False.elim (hn (.inr hm))

end Ternary.Pratincole
