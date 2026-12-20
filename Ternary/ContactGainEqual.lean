import Ternary.ContactGainParity
namespace Ternary.Active.Refine.Foot.Offset.Toll.Contact
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem sendBack (h : Double L) (i : Fin d) (c : Window d) :
    allAt i (fun v => emptyAt L v * vote L v i) c = vote L c i := by
  have he (u : Cut) : vote L (put c i u) i = vote L c i := by
    have a : serves L i (put c i u) ↔ serves L i c :=
      ⟨fun p => by simpa only [put_twice,put_back] using keep p (axis c i),fun p => keep p u⟩
    by_cases e : serves L i c
    · simp [vote,a.mpr e,e]
    simp [vote,mt a.mp e,e]
  have eq : allAt i (fun v => emptyAt L v * vote L v i) c =
      allAt i (emptyAt L) c * vote L c i := by
    simp only [allAt,sum4,sum3,he,Nat.add_mul]
  rw [eq]
  by_cases hi : serves L i c
  · obtain ⟨a,ha⟩ := hi.2
    have up := odd_unique h i c hi.1.1
    obtain ⟨_,_,_,_,_,e⟩ := arrange (fun _ => 0) a
    have ee := e (fun u => emptyAt L (put c i u))
    have low : 1 ≤ allAt i (emptyAt L) c := by
      unfold allAt; rw [←ee]; simp only [emptyAt,ha,ite_true]; omega
    rw [Nat.le_antisymm up low,Nat.one_mul]
  simp [vote,hi]


noncomputable def hits (L : List (Box d)) (j k : Fin d) (x : Window d) :=
  allAt j (fun y => vote L y k) x

theorem returns (h : Double L) (s : Island L K a i) (j k) :
    subtotal (holeAt L K j) (hits L j k) =
      census 1 1 (fun x => K x * vote L x j * vote L x k) := by
  let g (x) := K x * vote L x k
  let f (x) := emptyAt L x * vote L x j
  have e (x) : holeAt L K j x * hits L j k x = f x * allAt j g x := by
    by_cases u : serves L j x
    · simp only [f,holeAt,hits,allAt,sum4,sum3,g,s.closed x j u,←Nat.mul_add]
      ac_rfl
    simp [f,holeAt,vote,u]
  rw [subtotal,funext e,←line_swap j g f]
  simp only [f,sendBack h,g,Nat.mul_right_comm (K _) (vote L _ k)]

theorem opposite (h : Double L) (s : Island L K a i) (j k) :
    subtotal (holeAt L K j) (hits L j k) = subtotal (holeAt L K k) (hits L k j) := by
  rw [returns h s,returns h s]
  simp only [Nat.mul_right_comm (K _) (vote L _ j) (vote L _ k)]

theorem fill (w : Five L) (p : Top L j x) (jk : j ≠ k) (eq : rank L j = rank L k) :
    hits L j k x = 2 := by
  have m := SoloLine.twice w p.1 p.2 jk eq (b:=0) (c:=1) (f:=2) (by unfold Triple; decide)
  have n : vote L x k=0 := ite_eq_right (fun v => jk (p.1.2.2 k v.1.1).symm)
  rw [hits,allAt,sum4,sum3,←p.1.2.1,put_back,n,m]

variable {l : Fin d}

structure Exception (L : List (Box d)) (K : Window d → Nat) (x : Window d) (j : Fin d) : Prop where
  has : K x ≠ 0
  hole : count L x = 0
  dir : serves L j x
  solo : crowd L x = 1
  other : ∀ y k, K y ≠ 0 → count L y = 0 → serves L k y → y ≠ x → Top L k y

theorem orth (t : Exception L K x j) (jk : j ≠ k) : ¬serves L k x := by
  intro v
  have row (l) : (if l=j then 1 else 0) + (if l=k then 1 else 0) ≤ vote L x l := by
    by_cases p : l=j
    · subst l; simp [vote,t.dir,jk]
    by_cases q : l=k
    · subst l; simp [vote,v,p]
    simp [p,q]
  have u := sumI_mono row
  rw [sumI_add,sumI_delta,sumI_delta,←show crowd L x = sumI (vote L x) from rfl,t.solo] at u
  omega

theorem frontier (w : Five L) (t : Exception L K x j)
    (jk : j ≠ k) (kl : k ≠ l) (eq : rank L k = rank L l) :
    subtotal (holeAt L K k) (hits L k l) = 2*census 1 1 (holeAt L K k) := by
  have row (y) : holeAt L K k y * hits L k l y = 2*holeAt L K k y := by
    by_cases n : K y = 0
    · simp [holeAt,n]
    by_cases z : count L y=0
    · by_cases g : serves L k y
      · have e : y ≠ x := by intro u; subst y; exact orth t jk g
        rw [fill w (t.other y k n z g e) kl eq,Nat.mul_comm]
      simp [holeAt,vote,g]
    simp [holeAt,emptyAt,z]
  rw [subtotal,funext row,census_mul]

private theorem lone_eq {f g : Window d → Nat} (c : census 1 1 f = census 1 1 g)
    (q : ∀ y, y ≠ x → f y=g y) : f x = g x := by
  have test {f g : Window d → Nat} (c : census 1 1 f = census 1 1 g)
      (q : ∀ y, y ≠ x → f y=g y) : f x ≤ g x := by
    apply Nat.le_of_not_lt; intro e
    let B (y) := if y=x then 1 else 0
    have h (y) : g y + B y ≤ f y := by
      by_cases b : y=x
      · subst y; simpa [B] using Nat.succ_le_of_lt e
      simp [B,b,q y b]
    have t := census_mono 1 1 h
    rw [census_add,c] at t
    have m := point_lower B x
    rw [show B x=1 by simp [B]] at m; omega
  exact Nat.le_antisymm (test c q) (test c.symm fun y v => (q y v).symm)

theorem same (h : Double L) (w : Five L) (s : Island L K a i) (t : Exception L K x j)
    (jk : j ≠ k) (jl : j ≠ l) (ek : rank L j = rank L k) (el : rank L j = rank L l) :
    hits L j k x = hits L j l x := by
  by_cases ne : k=l
  · subst k; rfl
  have f := opposite h s k l
  rw [frontier w t jk ne (ek.symm.trans el),frontier w t jl (Ne.symm ne) (el.symm.trans ek)] at f
  have u := opposite h s j k
  have v := opposite h s j l
  rw [frontier w t jk (Ne.symm jk) ek.symm] at u
  rw [frontier w t jl (Ne.symm jl) el.symm] at v
  have m := u.trans (f.trans v.symm)
  have p (y) (ne : y ≠ x) : holeAt L K j y * hits L j k y = holeAt L K j y * hits L j l y := by
    by_cases n : K y = 0
    · simp [holeAt,n]
    by_cases z : count L y=0
    · by_cases g : serves L j y
      · have q := t.other y j n z g ne
        rw [fill w q jk ek,fill w q jl el]
      simp [holeAt,vote,g]
    simp [holeAt,emptyAt,z]
  have z := lone_eq m p
  have n : K x=1 := by have := s.binary x; have := t.has; omega
  simpa [holeAt,emptyAt,t.hole,vote,t.dir,n] using z

end Ternary.Active.Refine.Foot.Offset.Toll.Contact
