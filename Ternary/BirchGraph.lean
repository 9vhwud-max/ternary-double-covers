import Ternary.BirchMutual

/-! The thirteen first-two-layer templates, up to permutations fixing the centre. -/
namespace Ternary.Birch
open Lower Chart Joint Zinc
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open Wren

def templates : List Edges :=
  [ (0,0,4,0,4,0,0,0,0,0),
    (0,0,0,3,0,0,3,4,0,0),
    (0,0,0,3,0,3,0,4,0,0),
    (0,0,3,0,0,3,0,4,0,0),
    (0,0,3,0,3,0,0,4,0,0),
    (0,0,3,0,4,0,0,0,0,3),
    (0,0,3,0,4,0,0,3,0,0),
    (0,0,4,0,4,0,0,0,0,2),
    (0,0,4,0,4,0,0,0,1,1),
    (0,0,4,0,4,0,0,2,0,0),
    (0,0,4,0,4,0,1,0,1,0),
    (0,0,4,0,6,0,0,0,0,0),
    (0,0,5,0,5,0,0,0,0,0) ]

def moves : Edges → List Edges
  | (a,b,c,d,e,f,g,h,i,j) =>
  [ (a,b,c,d,e,f,g,h,i,j),
    (a,c,b,d,f,e,g,h,j,i),
    (b,a,c,d,e,h,i,f,g,j),
    (b,c,a,d,h,e,i,f,j,g),
    (c,a,b,d,f,h,j,e,g,i),
    (c,b,a,d,h,f,j,e,i,g),
    (a,e,f,g,b,c,d,h,i,j),
    (a,f,e,g,c,b,d,h,j,i),
    (e,a,f,g,b,h,i,c,d,j),
    (e,f,a,g,h,b,i,c,j,d),
    (f,a,e,g,c,h,j,b,d,i),
    (f,e,a,g,h,c,j,b,i,d),
    (b,e,h,i,a,c,d,f,g,j),
    (b,h,e,i,c,a,d,f,j,g),
    (e,b,h,i,a,f,g,c,d,j),
    (e,h,b,i,f,a,g,c,j,d),
    (h,b,e,i,c,f,j,a,d,g),
    (h,e,b,i,f,c,j,a,g,d),
    (c,f,h,j,a,b,d,e,g,i),
    (c,h,f,j,b,a,d,e,i,g),
    (f,c,h,j,a,e,g,b,d,i),
    (f,h,c,j,e,a,g,b,i,d),
    (h,c,f,j,b,e,i,a,d,g),
    (h,f,c,j,e,b,i,a,g,d) ]

def represented (x : Edges) := (moves x).any (fun y => decide (y ∈ templates))

set_option synthInstance.maxSize 512
local instance : DecidableRel (fun x y : Edges => y ∉ moves x) := fun x y =>
  inferInstanceAs (Decidable (¬y ∈ moves x))

theorem separate_templates :
    templates.length = 13 ∧ templates.Pairwise (fun x y => y ∉ moves x) := by
  decide +kernel

def check (n : Nat) :=
  upto (fun e =>
  upto (fun a =>
  upto (fun f =>
  upto (fun g =>
    decide (e < 3 ∧ a < 3 ∧ f < 3 ∧ g < 3) ||
  upto (fun b =>
  upto (fun h =>
  upto (fun i =>
    decide (e < 3 ∧ b < 3 ∧ h < 3 ∧ i < 3) ||
  upto (fun c =>
  upto (fun d =>
    let j := n-e-a-f-g-b-h-i-c-d
    decide (d+g+i+j=1) || !decide (admissible a b (4+c) d e f g h i j) ||
    represented (a,b,4+c,d,e,f,g,h,i,j))
      (n-e-a-f-g-b-h-i-c)) (n-e-a-f-g-b-h-i)) (n-e-a-f-g-b-h))
      (n-e-a-f-g-b)) (n-e-a-f-g)) (n-e-a-f)) (n-e-a)) (n-e)) n

set_option maxHeartbeats 24000000 in
private theorem computed {n} (small : n=4 ∨ n=6) : check n = true := by
  rcases small with rfl|rfl <;> decide +kernel

theorem use_check {a b c d e f g h i j : Nat}
    (s : a+b+c+d+e+f+g+h+i+j=8 ∨ a+b+c+d+e+f+g+h+i+j=10)
    (p : 4 ≤ c) (r : d+g+i+j ≠ 1) (q : admissible a b c d e f g h i j) :
    represented (a,b,c,d,e,f,g,h,i,j) = true := by
  let n := a+b+c+d+e+f+g+h+i+j-4
  have z := computed (n:=n) (by unfold n; omega)
  have hn : n+4 = a+b+c+d+e+f+g+h+i+j := by unfold n; omega
  have y := q
  unfold admissible at y
  unfold check at z
  have z := upto_use (v:=e) z (by omega)
  have z := upto_use (v:=a) z (by omega)
  have z := upto_use (v:=f) z (by omega)
  have z := upto_use (v:=g) z (by omega)
  rw [decide_eq_false (show ¬(e < 3 ∧ a < 3 ∧ f < 3 ∧ g < 3) by omega),Bool.false_or] at z
  have z := upto_use (v:=b) z (by omega)
  have z := upto_use (v:=h) z (by omega)
  have z := upto_use (v:=i) z (by omega)
  rw [decide_eq_false (show ¬(e < 3 ∧ b < 3 ∧ h < 3 ∧ i < 3) by omega),Bool.false_or] at z
  have z := upto_use (v:=c-4) z (by omega)
  have z := upto_use (v:=d) z (by omega)
  simp only [show 4+(c-4)=c by omega,show n-e-a-f-g-b-h-i-(c-4)-d=j by omega,
    decide_eq_false r,q,decide_true,Bool.not_true,Bool.false_or] at z
  exact z

theorem centre_two {d : Nat} {A : List (Box (d+1))} {p : Fin (d+1)}
    (h : Double A) (a : C A 0 = 0) (hp : Xi A p = 3) (v : Fin 3) :
    C (restrictList A p v) 0 = 2 := by
  have e := empty_faces A p
  simp only [sum3,a,hp] at e
  have z (w) : C (restrictList A p w) 0 ≤ 2 := by
    have := one_cut A p w
    have := empty_even (restrict_double h p w)
    omega
  have := z 0
  have := z 1
  have := z 2
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem spoke {d : Nat} {A : List (Box (d+1))} {p : Fin (d+1)}
    (h : Double A) (a : C A 0 = 0) (b : C A 1 = 3)
    {f} (u : Charged A p f) : deg A p ≠ 1 := by
  intro t
  have zero (v) : C (restrictList A p v) 1 = 0 := by
    have x := sumI_mono (fun j => show Y A p j v ≤ Xij A p j by
      by_cases e : p=j
      · simp [e,Y,Xij,total_const]
      have := Y_cap A p j e v
      rw [u.off j (Ne.symm e)] at this
      omega)
    rw [sumY] at x
    have := low_parity (restrict_double h p v)
    have := centre_two h a u.centre v
    unfold deg at t
    omega
  have q := width1 A p
  simp only [sum3,u.centre,b,zero,t] at q
  contradiction

variable {L : List (Box 5)} {s i j k l : Fin 5}

theorem move_frame (fr : Five s i j k l) {x : Edges}
    (u : x ∈ moves (edge L s i j k l)) :
    ∃ p q r t, Five s p q r t ∧ edge L s p q r t = x := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [moves,edge,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨i,j,k,l,five_intro si sj sk sl ij ik il jk jl kl,?_⟩
    rfl
  · refine ⟨i,j,l,k,five_intro si sj sl sk ij il ik jl jk kl.symm,?_⟩
    simp only [edge,Xij_symm L l k]
  · refine ⟨i,k,j,l,five_intro si sk sj sl ik ij il jk.symm kl jl,?_⟩
    simp only [edge,Xij_symm L k j]
  · refine ⟨i,k,l,j,five_intro si sk sl sj ik il ij kl jk.symm jl.symm,?_⟩
    simp only [edge,Xij_symm L k j,Xij_symm L l j]
  · refine ⟨i,l,j,k,five_intro si sl sj sk il ij ik jl.symm kl.symm jk,?_⟩
    simp only [edge,Xij_symm L l j,Xij_symm L l k]
  · refine ⟨i,l,k,j,five_intro si sl sk sj il ik ij kl.symm jl.symm jk.symm,?_⟩
    simp only [edge,Xij_symm L l k,Xij_symm L l j,Xij_symm L k j]
  · refine ⟨j,i,k,l,five_intro sj si sk sl ij.symm jk jl ik il kl,?_⟩
    simp only [edge,Xij_symm L j i]
  · refine ⟨j,i,l,k,five_intro sj si sl sk ij.symm jl jk il ik kl.symm,?_⟩
    simp only [edge,Xij_symm L j i,Xij_symm L l k]
  · refine ⟨j,k,i,l,five_intro sj sk si sl jk ij.symm jl ik.symm kl il,?_⟩
    simp only [edge,Xij_symm L j i,Xij_symm L k i]
  · refine ⟨j,k,l,i,five_intro sj sk sl si jk jl ij.symm kl ik.symm il.symm,?_⟩
    simp only [edge,Xij_symm L j i,Xij_symm L k i,Xij_symm L l i]
  · refine ⟨j,l,i,k,five_intro sj sl si sk jl ij.symm jk il.symm kl.symm ik,?_⟩
    simp only [edge,Xij_symm L j i,Xij_symm L l i,Xij_symm L l k]
  · refine ⟨j,l,k,i,five_intro sj sl sk si jl jk ij.symm kl.symm il.symm ik.symm,?_⟩
    simp only [edge,Xij_symm L j i,Xij_symm L l k,Xij_symm L l i,Xij_symm L k i]
  · refine ⟨k,i,j,l,five_intro sk si sj sl ik.symm jk.symm kl ij il jl,?_⟩
    simp only [edge,Xij_symm L k i,Xij_symm L k j]
  · refine ⟨k,i,l,j,five_intro sk si sl sj ik.symm kl jk.symm il ij jl.symm,?_⟩
    simp only [edge,Xij_symm L k i,Xij_symm L k j,Xij_symm L l j]
  · refine ⟨k,j,i,l,five_intro sk sj si sl jk.symm ik.symm kl ij.symm jl il,?_⟩
    simp only [edge,Xij_symm L k j,Xij_symm L k i,Xij_symm L j i]
  · refine ⟨k,j,l,i,five_intro sk sj sl si jk.symm kl ik.symm jl ij.symm il.symm,?_⟩
    simp only [edge,Xij_symm L k j,Xij_symm L k i,Xij_symm L j i,Xij_symm L l i]
  · refine ⟨k,l,i,j,five_intro sk sl si sj kl ik.symm jk.symm il.symm jl.symm ij,?_⟩
    simp only [edge,Xij_symm L k i,Xij_symm L k j,Xij_symm L l i,Xij_symm L l j]
  · refine ⟨k,l,j,i,five_intro sk sl sj si kl jk.symm ik.symm jl.symm il.symm ij.symm,?_⟩
    simp only [edge,Xij_symm L k j,Xij_symm L k i,Xij_symm L l j,Xij_symm L l i,Xij_symm L j i]
  · refine ⟨l,i,j,k,five_intro sl si sj sk il.symm jl.symm kl.symm ij ik jk,?_⟩
    simp only [edge,Xij_symm L l i,Xij_symm L l j,Xij_symm L l k]
  · refine ⟨l,i,k,j,five_intro sl si sk sj il.symm kl.symm jl.symm ik ij jk.symm,?_⟩
    simp only [edge,Xij_symm L l i,Xij_symm L l k,Xij_symm L l j,Xij_symm L k j]
  · refine ⟨l,j,i,k,five_intro sl sj si sk jl.symm il.symm kl.symm ij.symm jk ik,?_⟩
    simp only [edge,Xij_symm L l j,Xij_symm L l i,Xij_symm L l k,Xij_symm L j i]
  · refine ⟨l,j,k,i,five_intro sl sj sk si jl.symm kl.symm il.symm jk ij.symm ik.symm,?_⟩
    simp only [edge,Xij_symm L l j,Xij_symm L l k,Xij_symm L l i,Xij_symm L j i,Xij_symm L k i]
  · refine ⟨l,k,i,j,five_intro sl sk si sj kl.symm il.symm jl.symm ik.symm jk.symm ij,?_⟩
    simp only [edge,Xij_symm L l k,Xij_symm L l i,Xij_symm L l j,Xij_symm L k i,Xij_symm L k j]
  · refine ⟨l,k,j,i,five_intro sl sk sj si kl.symm jl.symm il.symm jk.symm ik.symm ij.symm,?_⟩
    simp only [edge,Xij_symm L l k,Xij_symm L l j,Xij_symm L l i,Xij_symm L k j,Xij_symm L k i,Xij_symm L j i]

theorem graph (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : C L 2 = 8 ∨ C L 2 = 10) :
    ∃ s i j k l, Five s i j k l ∧ Xi L s = 3 ∧ (∀ p, p ≠ s → Xi L p = 0) ∧
      edge L s i j k l ∈ templates := by
  obtain ⟨s,f,u⟩ := charge h a b
  obtain ⟨i,l,si,sl,il,_,_,four⟩ := u.mutual (by omega)
  obtain ⟨j,k,si,sl,sj,sk,il,ij,ik,lj,lk,jk,_⟩ := complete si sl il
  have fr := five_intro si sj sk sl ij ik il jk lj.symm lk.symm
  have m := edge_sum L fr
  simp only [wt,edge] at m
  have no := spoke h a b u
  unfold deg at no
  rw [five_sum fr,show Xij L s s = 0 by simp [Xij],
    Xij_symm L s i,Xij_symm L s j,Xij_symm L s k,Xij_symm L s l] at no
  have v : represented (edge L s i j k l) = true :=
    use_check (by rw [m]; exact c) four (by omega) (legal u h a fr)
  obtain ⟨x,mx,hx⟩ := List.any_eq_true.mp v
  obtain ⟨p,q,r,t,fr',e⟩ := move_frame fr mx
  exact ⟨s,p,q,r,t,fr',u.centre,u.off,e.symm ▸ of_decide_eq_true hx⟩

end Ternary.Birch
