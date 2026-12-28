import Ternary.RollerCount

/-! A literal slot drops the permission at two letter children. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem simple_down (h : Simple E) (u : Cut) : Simple (cutSheets u E) := by
  intro f hf
  obtain ⟨e,he,_,rfl⟩ := cut_mem.mp hf
  exact (h _ he).2

theorem simple_in (h : Simple E) (g : Simple R) : Simple (incoming none E R) := by
  have hn : Simple (newly E) := by
    induction E with
    | nil => simp [Simple,newly]
    | cons e E ih =>
      have hi := ih (fun _ x => h _ (List.mem_cons_of_mem _ x))
      intro f hf
      rw [newly] at hf
      split at hf
      · rcases List.mem_cons.mp hf with rfl|a
        · exact (h _ List.mem_cons_self).2
        exact hi _ a
      exact hi _ hf
  intro f hf
  simp only [incoming,Flycatcher.child,ite_true,List.mem_append] at hf
  exact hf.elim (simple_down g none _) (hn _)

theorem open_pos {e : Sheet (j+1)} (he : e∈E) (hf : e.1=none) :
    0<openCount E := by
  unfold openCount
  induction E with
  | nil => cases he
  | cons f E ih =>
    rw [total_cons]
    rcases List.mem_cons.mp he with rfl|t
    · simp [extra,hf];omega
    have := ih t
    omega

theorem literal {e : Sheet (j+1)} (h : Simple E) (he : e∈E)
    (hf : e.1≠none) : ∃ x, e.1=some (.one x) := ((h e he).1).resolve_left hf

theorem locked {e : Sheet (j+1)} {x : Fin 3} (he : e∈E) (hf : e.1=some (.one x)) :
    (0 < (cutSheets none E).length) ∧ ∀ v, v≠x → count E v<E.length := by
  have ha : admits none e.1=1 := by
    rw [hf];exact (by decide : ∀ a, admits none (some (.one a))=1) x
  refine ⟨List.length_pos_of_mem (cut_mem.mpr ⟨_,he,ha,rfl⟩),?_⟩
  intro v hv
  apply misses he
  rw [hf]
  exact (by decide : ∀ a b, a≠b → admits (some a) (some (.one b))≠1) v x hv

theorem separated_count {e f : Sheet (j+1)} (h : Simple E) (he : e∈E) (hg : f∈E)
    (hd : e.1≠f.1) (hu : e.1≠none) (hv : f.1≠none) (v : Fin 3) :
    count E v<E.length := by
  obtain ⟨x,hx⟩ := literal h he hu
  obtain ⟨y,hy⟩ := literal h hg hv
  by_cases b : v=x
  · exact (locked hg hy).2 v (by rintro rfl;exact hd (by rw [hx,hy,b]))
  exact (locked he hx).2 v b

end Ternary.Roller
