import Ternary.BlackcapDebit

/-! The three possible parity shapes of an omission sheet. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider

abbrev LetterPair := Ink × Ink

def sheet (l : List LetterPair) : Map2 :=
  pairs2 l (fun _ => 1) Prod.fst Prod.snd

theorem sheet_cons (w : LetterPair) (l : List LetterPair) (a b : Ink) :
    sheet (w::l) a b=allow w.1 a*allow w.2 b+sheet l a b := by
  simp [sheet,pairs2,total]

theorem sheet_zero (a b : Ink) : sheet [] a b=0 := rfl

theorem sheet_mass (l : List LetterPair) : area (sheet l)=4*l.length := by
  have u : total l (fun _ => 1) = l.length := by
    unfold total
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih,Nat.add_comm]
  have q := shade_sum l (fun _ => 1) Prod.fst
  have hr : horiz (sheet l)=(fun a => 2*shade l (fun _=>1) Prod.fst a) :=
    funext (sum_row l _ _ _)
  rw [area,hr]
  simp only [sum3] at q ⊢
  omega

/-- Boundary data shared by the three omission classes. -/
structure ParityShape (G : Map2) : Prop where
  limit : ∀ x y, G x y ≤ 1
  row : ∀ x, horiz G x=0 ∨ horiz G x=2
  col : ∀ y, vert G y=0 ∨ vert G y=2

theorem mod_sum (f : Ink → Nat) (z : Nat) (h : sum3 f = 2*z) :
    sum3 (fun i => f i%2)=0 ∨ sum3 (fun i => f i%2)=2 := by
  simp only [sum3] at h ⊢; omega

theorem sheet_shape (l : List LetterPair) : ParityShape (shade2 (sheet l)) := by
  constructor
  · intro x y; unfold shade2; omega
  · intro x
    exact mod_sum (sheet l x) _ (sum_row l (fun _ => 1) Prod.fst Prod.snd x)
  intro y
  apply mod_sum (fun x => sheet l x y) (shade l (fun _ => 1) Prod.snd y)
  unfold sheet; simp only [pairs2_comm l (fun _ => 1) Prod.fst Prod.snd _ y]
  exact sum_row _ _ _ _ _

theorem shade_size (l : List LetterPair) :
    area (shade2 (sheet l))≤4*l.length := by
  rw [←sheet_mass]
  apply grid_le; intro a b; unfold shade2; omega

theorem shade_one (l : List LetterPair) (hl : l.length=1) :
    area (shade2 (sheet l))=4 := by
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l with
    | cons b l => simp at hl
    | nil =>
      have e : shade2 (sheet [a])=sheet [a] := by
        funext x y
        simp only [shade2,sheet_cons,sheet_zero,allow]
        repeat' first | split | decide
      rw [e,sheet_mass]; rfl

variable {G : Map2} {x y : Ink}

theorem ParityShape.through (p : ParityShape G) (h : horiz G x=2) (z : G x y=0) :
    ∀ t, t≠y → G x t=1 := by
  intro t ne
  obtain ⟨s,sy,st⟩ := last_ink (Ne.symm ne)
  have := p.limit x t; have := p.limit x s
  rw [horiz,shuffled _ ne sy (Ne.symm st)] at h; omega

theorem ParityShape.all_rows (p : ParityShape G) (h : horiz G x=2)
    (v : vert G y=2) (z : G x y=0) : area G=6 := by
  have r (t : Ink) : horiz G t=2 := by
    by_cases a : t=x
    · exact a.symm ▸ h
    obtain ⟨s,sx,st⟩ := last_ink (Ne.symm a)
    rw [vert,shuffled _ a sx (Ne.symm st)] at v
    have := p.limit s y
    have e : G t y ≤ horiz G t := one3 _ _
    have := p.row t
    omega
  simp [area,sum3,r]

theorem ParityShape.shape (p : ParityShape G) :
    area G=0 ∨ area G=4 ∨ area G=6 := by
  have r (a : Ink) (ha : horiz G a=2) : 4≤area G := by
    apply Nat.le_of_not_lt; intro hu
    have hc (t : Ink) : vert G t=0 ∨ vert G t=2 := p.col t
    have ca := hc 0; have cb := hc 1; have cc := hc 2
    have e (b : Ink) : G a b ≤ vert G b := one3 (fun r => G r b) a
    have ea := e 0; have eb := e 1; have ec := e 2
    have ba := p.limit a 0; have bb := p.limit a 1; have bc := p.limit a 2
    rw [area_v,sum3] at hu; rw [horiz,sum3] at ha; omega
  have a := r 0; have b := r 1; have c := r 2
  have ha := p.row 0; have hb := p.row 1; have hc := p.row 2
  unfold area sum3 at a b c ⊢; omega

end Ternary.Blackcap
