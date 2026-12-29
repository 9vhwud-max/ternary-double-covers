import Ternary.CraneLight

/-! Three light planes fail even without a high direction at the centre. -/
namespace Ternary.Crane
open Lower Chart
set_option maxHeartbeats 2990000
set_option maxRecDepth 4096

open Poliolimnas Greylag Leafbird Rosella
theorem triangle {l : Layer} (a : Light (sheetA l)) (b : Light (sheetB l))
    (c : Light (sheetC l))
    (x : Cross (sheetB l) (sheetC l))
    (y : Cross (sheetA l) (turn (sheetC l)))
    (z : Cross (turn (sheetA l)) (turn (sheetB l))) : False := by
  have at' := reverse_light a
  have bt := reverse_light b
  have ct := reverse_light c
  have u := touched b c x
  have v := touched a ct y
  have w := touched at' bt z
  have h0 := dark a v w
  have h1 := dark at' w (by rw [turn_back];exact v)
  have h2 := dark ct (show 0<boundary (turn (sheetC l)) from v)
    (by rw [turn_back];exact u)
  have h3 := dark bt (show 0<boundary (turn (sheetB l)) from w)
    (by rw [turn_back];exact u)
  have := rising y
  have := rising z
  have := along a
  have := limit a
  omega

abbrev Cuts (n : Nat) := Path (Fin n)

/-- Uniform statement of the splitting and replacement rules. -/
structure Quote {n : Nat} (p : Cuts n → Nat) : Prop where
  same : ∀ {X Y}, X.Perm Y → p X=p Y
  two : ∀ {X i}, Valid X → Trogon.Starred X → Free X i →
    Greylag.four (fun u => p ((i,u)::X))=2*p X
  high : ∀ {X}, Valid X → X.length=n → Trogon.Starred X → p X=0 →
    ∃ i, (i,none)∈X ∧ ∀ v, 2≤p (Trogon.replaceStar X i v)

variable {p : Cuts 3 → Nat}

theorem beam (h : Quote p) (i j k : Fin 3) (v : [i,j,k].Nodup)
    (q : Plate) (t : ∀ x y, q x y=p [(j,x),(k,y),(i,none)])
    (m : p [(i,none)]≤2) : Light q := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at v
  have X (y : Cut) : Greylag.four (fun x => q x y)=2*p [(k,y),(i,none)] := by
    rw [funext (fun x => t x y)]
    exact h.two (by simp [Valid];grind) ⟨i,by simp⟩ (by simp [Free];grind)
  have Y (x : Cut) : Greylag.four (q x)=2*p [(j,x),(i,none)] := by
    have e (y : Cut) : q x y=p [(k,y),(j,x),(i,none)] :=
      (t x y).trans (h.same (.swap _ _ _))
    rw [funext e]
    exact h.two (by simp [Valid];grind) ⟨i,by simp⟩ (by simp [Free];grind)
  have J : Greylag.four (fun x => p [(j,x),(i,none)])=2*p [(i,none)] :=
    h.two (by simp [Valid]) ⟨i,by simp⟩ (by simp [Free];grind)
  have M : Leafbird.mass q=4*p [(i,none)] := by
    simp only [Leafbird.mass,Y,Rosella.four_mul,J];omega
  have R : rate q=p [(i,none)] := by rw [rate,M];omega
  refine ⟨⟨fun x => ?_,fun y => ?_,by rw [M,R]⟩,by rw [R];exact m⟩
  · rw [Y];omega
  change Greylag.four (fun x => q x y)%2=0
  rw [X];omega

end Ternary.Crane
