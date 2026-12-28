import Ternary.RosefinchExtract

/-! Two possible column types and their tail projections. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

def Panel (L : List (Box j)) : Prop :=
  ∀ i, (∀ c∈L, zed (axis c i)=0) ∨ ∃ v, ∀ c∈L, axis c i=.one v

def Aligned (b : Box j) (L : List (Box j)) := ∀ c∈L, Same b c

def Row (B : List (Box (j+1))) := B.map fun c => c.2
def Single (B : List (Box (j+1))) (a : Fin 3) := ∀ c∈B, c.1=.one a
def DoubleSide (B : List (Box (j+1))) := ∀ c∈B, zed c.1=0

theorem fork (h : Panel B) : DoubleSide B ∨ ∃ a, Single B a := h 0

theorem panel_sub (h : Panel B) (q : L ⊆ Row B) : Panel L := by
  intro i
  rcases h i.succ with g|⟨a,g⟩
  · left;intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (q hc)
    exact g x hx
  right;refine ⟨a,fun c hc => ?_⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (q hc)
  exact g x hx

theorem align_sub (h : Aligned r B) (q : L ⊆ Row B) : Aligned r.2 L := by
  intro c hc i
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (q hc)
  exact h x hx i.succ

theorem crop_row (B : List (Box (j+1))) (u : Cut) : crop u B ⊆ Row B :=
  crop_sub (C:=B) (fun _ h => h) u

theorem panel_align (h : Panel L) (hc : c∈L) (e : Same b c) : Aligned b L := by
  intro x hx i
  rw [e i]
  rcases h i with g|⟨a,g⟩ <;> rw [g c hc,g x hx]

theorem single_sum {a : Fin 3} (h : Single B a) (u : Cut) (w : Window j) :
    total B (vol (d:=j+1) (u,w))=overlap u (.one a)*total (Row B) (vol w) := by
  induction B with
  | nil => simp [Row,total]
  | cons c B ih =>
    rw [total_cons,show vol (d:=j+1) (u,w) c = overlap u c.1 * vol w c.2 from rfl,
      h c List.mem_cons_self,ih (fun b g => h _ (List.mem_cons_of_mem c g))]
    simp [Row,total_cons,Nat.mul_add]

theorem double_sum (h : DoubleSide B) (w : Window j) :
    total B (vol (d:=j+1) (none,w))=2*total (Row B) (vol w) := by
  induction B with
  | nil => simp [Row,total]
  | cons c B ih =>
    have e : overlap none c.1=2 := by
      have g := h c List.mem_cons_self
      cases e : c.1 <;> simp [e,zed,overlap] at g ⊢
      exact (by decide : ∀ x, (Side.omitOne x).hit 0+(Side.omitOne x).hit 1+(Side.omitOne x).hit 2=2) _
    rw [total_cons,show vol (d:=j+1) (none,w) c = overlap none c.1 * vol w c.2 from rfl,
      e,ih (fun b g => h _ (List.mem_cons_of_mem c g))]
    simp [Row,total_cons,Nat.mul_add]

theorem letter_sum (B : List (Box (j+1))) (a : Fin 3) (w : Window j) :
    total B (vol (d:=j+1) (some a,w))=total (crop (some a) B) (vol w) := by
  simp [crop_total]

end Ternary.Rosefinch
