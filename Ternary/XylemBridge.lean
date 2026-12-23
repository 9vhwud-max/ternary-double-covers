import Ternary.XylemAxis

/-! Relate literal binary-word frequencies to the four rows. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def table (L : List (Box 4)) : P4 :=
  ((((Joint.freq L (false,false,false,false,()),Joint.freq L (true,false,false,false,())),(Joint.freq L (false,true,false,false,()),Joint.freq L (true,true,false,false,()))),
   ((Joint.freq L (false,false,true,false,()),Joint.freq L (true,false,true,false,())),(Joint.freq L (false,true,true,false,()),Joint.freq L (true,true,true,false,())))),
   (((Joint.freq L (false,false,false,true,()),Joint.freq L (true,false,false,true,())),(Joint.freq L (false,true,false,true,()),Joint.freq L (true,true,false,true,()))),
   ((Joint.freq L (false,false,true,true,()),Joint.freq L (true,false,true,true,())),(Joint.freq L (false,true,true,true,()),Joint.freq L (true,true,true,true,())))))

theorem table_prof (L : List (Box 4)) : table L = prof4 L := by
  have hs {d : Nat} (B : Box d) (m : Word Bool d) : Joint.atom B m = indicator B m := by
    induction d with
    | zero => rfl
    | succ n ih =>
      simp only [Joint.atom,indicator,ih]
      cases B.1 <;> cases m.1 <;> rfl
  have hf (m : Word Bool 4) : Joint.freq L m = Support.freq L m :=
    congrArg (total L) (funext fun x => hs x m)
  simp only [table, prof4, Prod.mk.injEq]
  repeat' first | exact hf _ | constructor

def mass (A B : P3) := add A (add B B)
def pass (A B : P3) := test3 (mass A B) (add A B)
def scan (x : P4) :=
  pass (l400 x) (l401 x) && pass (l410 x) (l411 x) &&
  pass (l420 x) (l421 x) && pass (l430 x) (l431 x)

def part (L : List (Box 4)) (i : Fin 4) (b : Bool) : P3 :=
  shape (Joint.freq L (Joint.insert i b (false,false,false,())))
    (Joint.freq L (Joint.insert i b (true,false,false,())))
    (Joint.freq L (Joint.insert i b (false,true,false,())))
    (Joint.freq L (Joint.insert i b (true,true,false,())))
    (Joint.freq L (Joint.insert i b (false,false,true,())))
    (Joint.freq L (Joint.insert i b (true,false,true,())))
    (Joint.freq L (Joint.insert i b (false,true,true,())))
    (Joint.freq L (Joint.insert i b (true,true,true,())))

theorem axis_row {L : List (Box 4)} (h : Double L) (i : Fin 4) :
    Row (mass (part L i false) (part L i true)) (add (part L i false) (part L i true))
      (raw3 (restrictList L i 0)) (raw3 (restrictList L i 1)) (raw3 (restrictList L i 2)) := by
  have e (m : Word Bool 3) := Joint.together L i m
  simp only [sum3,Nat.two_mul] at e
  have g (v : Fin 3) :
      fits (raw3 (restrictList L i v)) (add (part L i false) (part L i true)) = true := by
    simp only [fits,part,add,shape,raw3,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨decide_eq_true (Joint.cap L i _ v), decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,
      decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩
  refine ⟨plane (restrict_double h i _),plane (restrict_double h i _),
    plane (restrict_double h i _),?_,g _,g _,g _⟩
  simp only [mass,part,add,shape,raw3,Prod.mk.injEq]
  exact ⟨⟨⟨e _,e _⟩,e _,e _⟩,⟨e _,e _⟩,e _,e _⟩

theorem scan_ok {L : List (Box 4)} (h : Double L) : scan (table L) = true := by
  have a (i : Fin 4) := (axis_row h i).check
  simp only [scan,Bool.and_eq_true]
  exact ⟨⟨⟨a 0,a 1⟩,a 2⟩,a 3⟩

def mass4 (x : P4) : Nat := c40 x + c41 x + c42 x + c43 x + c44 x
def vol4 (x : P4) : Nat := c40 x + 2*c41 x + 4*c42 x + 8*c43 x + 16*c44 x

theorem rank_table (L : List (Box 4)) (w : Nat → Nat) :
    total L (fun x => w (pairs x)) =
    c40 (table L)*w 0 + c41 (table L)*w 1 + c42 (table L)*w 2 +
    c43 (table L)*w 3 + c44 (table L)*w 4 := by
  rw [Joint.profile]
  simp [Joint.maskSum,Joint.pop,c40,c41,c42,c43,c44,table,Nat.add_mul]
  omega

theorem mass_table (L : List (Box 4)) : mass4 (table L) = L.length := by
  simpa only [mass4,total_const,Nat.one_mul,Nat.mul_one] using
    (rank_table L (fun _ => 1)).symm

theorem volume_table {L : List (Box 4)} (h : Double L) : vol4 (table L) = 162 := by
  have eq := volume h
  rw [rank_table L (fun j => 2^j)] at eq
  simp only [Nat.mul_comm,Nat.pow_zero,Nat.one_mul] at eq
  exact eq

end Ternary.Xylem
