import Ternary.EiderFork

namespace Ternary.Eider
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}

/-! A parity-sensitive price including repeated cross-sections. -/

section
def weight3 (u v w : Nat) := 1+u*v+u*w+v*w

def idle (n : Nat) := 1-n%2

def cost (F : Map3) (a b c : Ink) :=
  big (F a b c) * weight3 (idle (horiz (pageZ F c) a))
    (idle (vert (pageZ F c) b)) (idle (sum3 (F a b)))

def toll (F : Map3) := volume3 (cost F)

variable {F : Map3}

theorem cost_rotate (F : Map3) : cost (turn F) = turn (cost F) := by
  funext a b c
  have cycle (s t u : Nat) : weight3 u s t=weight3 s t u := by
    unfold weight3; rw [Nat.mul_comm u s,Nat.mul_comm u t]; omega
  exact congrArg (fun n => big (F c a b)*n)
    (cycle (idle (horiz (pageZ F b) c)) (idle (vert (pageZ F b) a)) (idle (sum3 (F c a))))

theorem toll_rotate (F : Map3) : toll (turn F)=toll F := by
  rw [toll,cost_rotate,volume_rotate,toll]

theorem population_le (F : Map3) : population F ≤ toll F := by
  apply volume_mono
  intro a b c
  apply Nat.le_mul_of_pos_right
  unfold weight3; omega

theorem only_line (n : population F<2) (a b c : Ink) (h : 2≤F a b c)
    (q : F a b c=2) (s : Stack F) : sum3 (F a b)=4 := by
  have e : sum3 (fun z => big (F a b z)) ≤ population F :=
    volume_line (fun i j k => big (F i j k)) a b
  obtain ⟨u,v,hu,hv,huv⟩ := other_two c
  rw [shuffled _ hu hv huv,big_eq h] at e
  have m := s.vertical a b c
  rw [shuffled _ hu hv huv] at m ⊢
  unfold big at e
  split at e <;> split at e <;> omega

theorem Fork.pay (h : Fork F x y) (r : Realized F) : 4≤toll F := by
  have hn := population_le F
  by_cases e : population F<4
  · have g (a b c : Ink) (p : 2≤F a b c) :
        F a b c=2 ∧ horiz (pageZ F c) a=4 ∧ vert (pageZ F c) b=4 :=
      (r.stack.top c).four (h.thin r.stack e c) a b p
    by_cases n : population F<2
    · obtain ⟨a,b,c,hp⟩ := h.heavy r
      obtain ⟨p,q,u⟩ := g a b c hp
      apply Nat.le_trans _ (volume_one (cost F) a b c)
      rw [cost,big_eq hp,q,u,only_line n a b c hp p r.stack]
      decide
    have m : 2*population F ≤ toll F := by
      have mult (G : Map3) : volume3 (fun a b c => 2*G a b c)=2*volume3 G := by
        simp only [volume3,area,horiz,pageZ,sum3,Nat.mul_add]
      unfold population
      rw [←mult]
      apply volume_mono
      intro a b c
      by_cases bq : 2≤F a b c
      · obtain ⟨_,q,u⟩ := g a b c bq
        rw [cost,big_eq bq,q,u]
        simp only [weight3,show idle 4=1 by decide,Nat.one_mul,Nat.mul_one]
        omega
      simp [big,bq]
    omega
  omega

theorem Fork.repeated {a b : Ink} (h : Fork F x y) (p : Fork F a b)
    (ne : x≠a ∨ y≠b) (s : Stack F) : 12≤toll F := by
  obtain ⟨hx,hy⟩ := (h 0).rows (p 0) ne
  obtain ⟨i,ix,ia⟩ := last_ink hx
  obtain ⟨j,jy,jb⟩ := last_ink hy
  have e (c : Ink) : F i j c=2 ∧ horiz (pageZ F c) i=4 ∧ vert (pageZ F c) j=4 :=
    Corner.third (s.top c) (h c) (p c) ia ix jb jy hx hy
  have u : sum3 (F i j)=6 := by rw [sum3,(e 0).1,(e 1).1,(e 2).1]
  apply Nat.le_trans _ (volume_line (cost F) i j)
  apply lower3 (n:=4)
  intro c
  rw [cost,(e c).1,(e c).2.1,(e c).2.2,u]
  decide
end

/-! A single price across all three orientations. -/

section
open scoped Classical

noncomputable def flag (F : Map3) (a b : Ink) := if Fork F a b then 1 else 0
noncomputable def countForks (F : Map3) := area (flag F)
noncomputable def totalForks (F : Map3) :=
  countForks F + countForks (turn F) + countForks (turn (turn F))

variable {F : Map3}

theorem fork_present (h : 0<countForks F) : ∃ a b, Fork F a b := by
  apply Classical.byContradiction
  intro e
  have eq (a b : Ink) : flag F a b=0 :=
    ite_eq_right (fun t => e ⟨a,b,t⟩)
  simp [countForks,area,horiz,sum3,eq] at h

theorem fork_row (F : Map3) (a : Ink) : horiz (flag F) a ≤ 1 := by
  by_cases e : ∃ b, Fork F a b
  · obtain ⟨b,hb⟩ := e
    have hz (t : Ink) (ht : t≠b) : flag F a t=0 := by
      apply ite_eq_right
      intro ht'
      exact ((ht' 0).rows (hb 0) (Or.inr ht)).1 rfl
    obtain ⟨u,v,hu,hv,huv⟩ := other_two b
    rw [horiz,shuffled _ hu hv huv,hz u hu,hz v hv]
    simp [flag,hb]
  have hz (b : Ink) : flag F a b=0 := ite_eq_right (fun q => e ⟨b,q⟩)
  simp [horiz,sum3,hz]

theorem fork_single (_h : Fork F x y)
    (e : ¬∃ a b, Fork F a b ∧ (x≠a ∨ y≠b)) : countForks F≤1 := by
  have hz (a : Ink) (ha : a≠x) : horiz (flag F) a=0 := by
    have hh (b : Ink) : flag F a b=0 :=
      ite_eq_right (fun q => e ⟨a,b,q,.inl (Ne.symm ha)⟩)
    simp [horiz,sum3,hh]
  obtain ⟨a,b,ha,hb,hab⟩ := other_two x
  rw [countForks,area,shuffled _ ha hb hab,hz a ha,hz b hb]
  have := fork_row F x
  omega

theorem one_price (r : Realized F) : 4*countForks F≤toll F := by
  by_cases n : 0<countForks F
  · obtain ⟨x,y,h⟩ := fork_present n
    by_cases e : ∃ a b, Fork F a b ∧ (x≠a ∨ y≠b)
    · obtain ⟨a,b,p,t⟩ := e
      have := h.repeated p t r.stack
      have : countForks F ≤ 3*1 := bounded3 _ (fork_row F)
      omega
    have := h.pay r; have := fork_single h e; omega
  omega

theorem exclusive (h : 0<countForks F) : countForks (turn F)=0 := by
  obtain ⟨a,b,e⟩ := fork_present h
  by_cases n : 0<countForks (turn F)
  · obtain ⟨s,t,p⟩ := fork_present n
    exact False.elim (e.excludes p)
  omega

/-- Count all three possible orientations together. -/
theorem three_price (r : Realized F) : 4*totalForks F≤toll F := by
  have a := one_price r
  have b := one_price r.rotate
  have c := one_price r.rotate.rotate
  rw [toll_rotate] at b
  rw [toll_rotate,toll_rotate] at c
  have e := exclusive (F:=F)
  have f := exclusive (F:=turn F)
  have g : 0<countForks (turn (turn F)) → countForks F=0 :=
    exclusive (F:=turn (turn F))
  unfold totalForks
  omega
end

/-! A sharp six-word example with just one heavy point. -/

section
def exampleWords : List (Ink × Ink × Ink) :=
  [(0,0,0),(0,0,1),(0,1,2),(1,2,0),(1,2,1),(2,2,2)]

def specimen : Map3 := fun a b c =>
  pairs3 exampleWords Prod.fst (fun e => e.2.1) (fun e => e.2.2) a b c / 2

theorem specimen_grid : Realized specimen :=
  ⟨_,exampleWords,Prod.fst,(fun e => e.2.1),(fun e => e.2.2),by decide⟩

theorem specimen_price : population specimen=1 ∧ toll specimen=4 := by decide

theorem specimen_sharp : totalForks specimen=1 ∧ 4*totalForks specimen=toll specimen := by
  have e : Fork specimen 0 2 := by
    intro t
    rcases ink3 t with rfl|rfl|rfl <;> constructor <;> decide
  have lower : flag specimen 0 2 ≤ countForks specimen := grid_one _ _ _
  rw [show flag specimen 0 2=1 from ite_eq_left e] at lower
  have p : countForks specimen≤totalForks specimen := by unfold totalForks; omega
  have := three_price specimen_grid
  have := specimen_price
  omega
end

end Ternary.Eider
