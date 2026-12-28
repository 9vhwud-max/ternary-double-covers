import Ternary.SungrebeRetain

/-! State prices for four templates and propagated sheets. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

def Price (A : List (List (Box d))) (M : List (Box d)) (R : List (Sheet d)) (x : Nat) :=
  2^d+groups A ≤ size A M+R.length+x

/-- The only charges not covered by three-slot rounding. In a four-sheet
state, an aligned first pair suffices for a discount. -/
def Enough (h : Nat) (R : List (Sheet d)) (x : Nat) :=
  (R.length=4 → 4≤x ∨ (Twins R ∧ 2≤x)) ∧
  (R.length=3 → 1≤x) ∧ (R.length=2 → h=2 → 1≤x)

def Budget (d : Nat) :=
  ∀ {A : List (List (Box d))} {M : List (Box d)} {R T : List (Sheet d)} {x : Nat},
    Solid A → Drawn A T → Filled A M R → T.length+R.length≤4 →
      Enough T.length R x → Price A M R x

def Pay (S Q : List (Sheet (d+1))) (x : Nat) :=
  ∀ F : List (Sheet d), (cutSheets none S).length+F.length≤S.length →
    ∃ g : Cut → Nat,
      (∀ u, Enough (cutSheets u S).length (child Q F u) (g u)) ∧
      total Q extra+Greylag.four g≤2*x+1

theorem close_step (ih : Budget d) (hs : Solid V) (hd : Drawn V S) (ht : Filled V P Q)
    (hh : S.length+Q.length≤4) (hp : Pay S Q x) : Price V P Q x := by
  obtain ⟨F,hf,hg⟩ := exchange_bill hs hd
  obtain ⟨g,he,hn⟩ := hp F hg
  have hw := four_mono (f:=fun u => 2^d+groups (descend u V))
    (g:=fun u => size (descend u V) (crop u P)+(child Q F u).length+g u)
    (fun u => ih (solid_children hs u) (reduced hd u)
      (propagate ht (fun _ => Iff.rfl) hf u) (Nat.le_trans (children_fit hg Q u) hh) (he u))
  have c : Greylag.four (fun _ => 2^d) = 4*2^d := by simp only [Greylag.four];omega
  rw [four_add,four_add,four_add,step_cost,c,child_sum,sheet_total] at hw
  have := hf.2
  unfold Price
  rw [Nat.pow_succ]
  omega

theorem pivot {r : Motion (d+1)} (hr : Direct r) (ih : Budget d) (hs : Solid V)
    (hd : Drawn V S) (ht : Filled V P Q) (hh : S.length+Q.length≤4)
    (hp : Pay (S.map r.tag) (Q.map r.tag) x) : Price V P Q x := by
  obtain ⟨hc,hg,hw⟩ := transported r hr hd hs ht
  have := close_step ih hg hc hw (by simpa using hh) hp
  unfold Price at this ⊢
  rwa [(accounts r V P).1,(accounts r V P).2,List.length_map] at this

theorem collapse {U : List (Sheet d)} (hs : Solid A) (hd : Drawn A T) (ht : Filled A M R)
    (hl : T.length+U.length≤3) (hx : U.length+(U.length-2)≤R.length+x)
    (hu : ∀ w, Omit R w → Omit U w) : Price A M R x := by
  have hf : Filled A M U := fun w => (ht w).imp (hu w) id
  have := allowance d hs hd hf hl
  unfold Limit at this
  unfold Price
  omega

end Ternary.Sungrebe
