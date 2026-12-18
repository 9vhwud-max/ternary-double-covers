import Ternary.Isometry
import Ternary.OptimalSupport

/-! Place the unique distinguished coordinate first by swapping axes.
Then split the actual list into nine thin and two times six large boxes. -/
namespace Ternary.Label
open Support Lower

private def sw (i j : Fin 4) := if j=0 then i else if j=i then 0 else j

private def changeAxis (i : Fin 4) : Move :=
  ⟨sw i,sw i,(by revert i; decide),(by revert i; decide),fun _ => .abc⟩

private def swapWord {α : Type} (i : Fin 4) (x : Word α 4) : Word α 4 :=
  (entry x (sw i 0),entry x (sw i 1),entry x (sw i 2),entry x (sw i 3),())

private theorem swap_box (i : Fin 4) : (changeAxis i).box = swapWord i := by
  funext x
  simp [changeAxis,Move.box,identity_letter,swapWord]
  rfl

private theorem swap_hit (i : Fin 4) (b : Box 4) (x : Point 4) :
    hit (swapWord i b) x = hit b (swapWord i x) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [hit,swapWord,sw,entry] <;> ac_rfl

private theorem swap_freq (i : Fin 4) (L : List (Box 4)) (y : Word Bool 4) :
    freq (L.map (swapWord i)) y = freq L (swapWord i y) := by
  have e (x : Box 4) : indicator (swapWord i x) y = indicator x (swapWord i y) := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [indicator,swapWord,sw,entry] <;> ac_rfl
  unfold freq total
  rw [List.map_map]
  exact congrArg List.sum (congrArg (fun f => L.map f) (funext e))

private theorem swap_double (i : Fin 4) {L : List (Box 4)} (h : Double L) :
    Double (L.map (swapWord i)) := by
  intro x
  unfold tally
  rw [List.map_map]
  refine Eq.trans ?_ (h (swapWord i x))
  exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => swap_hit i b x))

private def one : Word Bool 4 := (true,false,false,false,())
private def three : Word Bool 4 := (false,true,true,true,())
private def four : Word Bool 4 := (true,true,true,true,())

private theorem first_axis {L : List (Box 4)} (h : Double L) (hl : L.length=21) :
    ∃ A : List (Box 4), Iso L A ∧ Double A ∧ A.length=21 ∧
      freq A one=9 ∧ freq A three=6 ∧ freq A four=6 := by
  have hc := optimal_four_support h hl
  simp only [concentrated,prof4,Prod.mk.injEq] at hc
  suffices hh : ∃ i : Fin 4, freq L (swapWord i one) = 9 ∧ freq L (swapWord i three) = 6 ∧
      freq L (swapWord i four) = 6 by
    obtain ⟨i,ha,hb,hd⟩ := hh
    exact ⟨L.map (swapWord i),⟨changeAxis i,by rw [swap_box]⟩,swap_double i h,
      by rw [List.length_map,hl],by rw [swap_freq,ha],by rw [swap_freq,hb],by rw [swap_freq,hd]⟩
  rcases hc with hx|hx|hx|hx
  · refine ⟨0,?_⟩; simp [swapWord,sw,entry,one,three,four]; grind
  · refine ⟨1,?_⟩; simp [swapWord,sw,entry,one,three,four]; grind
  · refine ⟨2,?_⟩; simp [swapWord,sw,entry,one,three,four]; grind
  · refine ⟨3,?_⟩; simp [swapWord,sw,entry,one,three,four]; grind

private theorem kind (b : Box 4) :
    (indicator b one=0 ∧ indicator b three=0 ∧ indicator b four=0) ∨
    (∃ p, b = thin p) ∨ (∃ p, b = thick p) ∨ (∃ p, b = full p) := by
  rcases b with ⟨a,b,c,d,⟨⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact Or.inl ⟨rfl,rfl,rfl⟩
          | exact Or.inr (Or.inl ⟨(_,_,_,_,()),rfl⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨(_,_,_,_,()),rfl⟩))
          | exact Or.inr (Or.inr (Or.inr ⟨(_,_,_,_,()),rfl⟩))

private theorem fits (A : List (Box 4)) : freq A one+freq A three+freq A four ≤ A.length := by
  induction A with
  | nil => exact Nat.le_refl 0
  | cons b B ih =>
    have he : indicator b one+indicator b three+indicator b four ≤ 1 := by
      rcases kind b with ⟨ha,hb,hc⟩|⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
      · omega
      all_goals rcases p with ⟨i,x,y,z,⟨⟩⟩; exact Nat.le_refl 1
    simp only [freq,total_cons,List.length_cons] at ih ⊢
    omega

abbrev Records := List (Fin 3 × Point 3)

private theorem partition_list (A : List (Box 4))
    (h : freq A one+freq A three+freq A four = A.length) :
    ∃ U V W : Records, U.length = freq A one ∧ V.length = freq A three ∧
    W.length = freq A four ∧ A.Perm (U.map thin ++ (V.map thick ++ W.map full)) := by
  induction A with
  | nil => exact ⟨[],[],[],rfl,rfl,rfl,List.Perm.refl _⟩
  | cons b B ih =>
    have e00 (p : Fin 3 × Point 3) : indicator (thin p) one = 1 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have e01 (p : Fin 3 × Point 3) : indicator (thin p) three = 0 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have e02 (p : Fin 3 × Point 3) : indicator (thin p) four = 0 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have e10 (p : Fin 3 × Point 3) : indicator (thick p) one = 0 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have e11 (p : Fin 3 × Point 3) : indicator (thick p) three = 1 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have e12 (p : Fin 3 × Point 3) : indicator (thick p) four = 0 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have e20 (p : Fin 3 × Point 3) : indicator (full p) one = 0 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have e21 (p : Fin 3 × Point 3) : indicator (full p) three = 0 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have e22 (p : Fin 3 × Point 3) : indicator (full p) four = 1 := by rcases p with ⟨a,b,c,d,⟨⟩⟩; rfl
    have hB := fits B
    simp only [freq,total_cons,List.length_cons] at h hB ⊢
    rcases kind b with ⟨ha,hb,hc⟩|⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
    · omega
    all_goals
      simp only [e00,e01,e02,e10,e11,e12,e20,e21,e22,Nat.zero_add] at h ⊢
      obtain ⟨U,V,W,hu,hv,hw,hp⟩ := ih (by unfold freq; omega)
    · exact ⟨p::U,V,W,by rw [List.length_cons,hu,Nat.add_comm];rfl,hv,hw,
        List.Perm.cons _ hp⟩
    · exact ⟨U,p::V,W,hu,by rw [List.length_cons,hv,Nat.add_comm];rfl,hw,
        List.perm_cons_append_cons _ hp⟩
    · refine ⟨U,V,p::W,hu,hv,by rw [List.length_cons,hw,Nat.add_comm];rfl,?_⟩
      rw [← List.append_assoc] at hp ⊢
      exact List.perm_cons_append_cons _ hp

private theorem tally_perm {A B : List (Box 4)} (p : A.Perm B) (x : Point 4) :
    tally A x = tally B x := by
  induction p with
  | nil => rfl
  | cons b h ih => simp only [tally,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]
  | swap => simp only [tally,List.map_cons,List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem split_optimal {L : List (Box 4)} (h : Double L) (hl : L.length=21) :
    ∃ U V W : Records, U.length = 9 ∧ V.length = 6 ∧ W.length = 6 ∧
    Double (U.map thin ++ (V.map thick ++ W.map full)) ∧
    Iso L (U.map thin ++ (V.map thick ++ W.map full)) := by
  obtain ⟨A,hi,hd,ha,hu,hv,hw⟩ := first_axis h hl
  obtain ⟨U,V,W,h1,h2,h3,hp⟩ := partition_list A (by omega)
  exact ⟨U,V,W,h1.trans hu,h2.trans hv,h3.trans hw,
    fun x => (tally_perm hp x).symm.trans (hd x),hi.trans (Iso.of_perm hp)⟩

end Ternary.Label
