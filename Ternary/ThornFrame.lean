import Ternary.ThornMap

/-! Select a narrowest marked direction and transport the entire actual cover. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {s i j k l : Fin 5} {L : List (Box 5)}

theorem narrowest (h : Double L) (m : L.length=41) :
    ∃ s v, (restrictList L s v).length=21 ∧ ∀ i, min (Birch.size L s) 66 ≤ Birch.size L i := by
  obtain ⟨s,v,a⟩ := Quill.minimum_section h m
  suffices ∀ n : Nat, (∃ j u, (restrictList L j u).length=21 ∧ Birch.size L j=n) →
      ∃ j u, (restrictList L j u).length=21 ∧ ∀ i, min (Birch.size L j) 66 ≤ Birch.size L i
      from this _ ⟨s,v,a,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨j,u,t,rfl⟩
    by_cases p : ∃ i, Birch.size L i < min (Birch.size L j) 66
    · obtain ⟨i,e⟩ := p
      apply ih (Birch.size L i) (by omega)
      have d (w) := four_exact.2 _ (restrict_double h i w)
      have := d 0; have := d 1; have := d 2
      simp only [Birch.size,sum3] at e
      rcases (show (restrictList L i 0).length=21 ∨ (restrictList L i 1).length=21 ∨
          (restrictList L i 2).length=21 by omega) with w|w|w
      · exact ⟨i,0,w,rfl⟩
      · exact ⟨i,1,w,rfl⟩
      · exact ⟨i,2,w,rfl⟩
    exact ⟨j,u,t,fun i => Nat.le_of_not_lt (fun e => p ⟨i,e⟩)⟩

theorem fill_frame : ∀ s l : Fin 5, s ≠ l → ∃ i j k, Five s i j k l := by
  unfold Five
  decide +kernel

private theorem retotal (f : Box 5 → Box 5) (A : List (Box 5)) (w : Box 5 → Nat) :
    total (A.map f) w = total A (fun b => w (f b)) := by
  induction A with
  | nil => rfl
  | cons b A ih => simp only [List.map_cons,total_cons,ih]

private theorem same (L : List (Box 5)) (f : Box 5 → Box 5) (i j : Fin 5)
    (hf : ∀ a, axis (f a) i = axis a j) (v : Fin 3) :
    (restrictList (L.map f) i v).length = (restrictList L j v).length := by
  have a (A : List (Box 4)) : A.length = total A (fun _ => 1) :=
    by rw [total_const,Nat.one_mul]
  rw [a,a,restrict_total,restrict_total,retotal]
  simp only [hf]

theorem moved_Y (L : List (Box 5)) (fr : Five s i j k l) (v : Fin 3) :
    Joint.Y (L.map (arrange s i j k l)) 4 3 v = Joint.Y L s l v := by
  have t : s ≠ l := fr.2.2.2.1
  simp only [Joint.Y,retotal,t,show (4 : Fin 5)≠3 by decide,ite_false,ordered_pairs fr]
  rfl

theorem moved_all (L : List (Box 5)) (s i j k l : Fin 5) (u : Fin 5) :
    ∃ t, Birch.size (L.map (arrange s i j k l)) u=Birch.size L t := by
  have one (a b : Fin 5) (p : ∀ x, axis (arrange s i j k l x) a=axis x b) :
      Birch.size (L.map (arrange s i j k l)) a=Birch.size L b := by
    simp only [Birch.size,sum3,same L _ a b p]
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨i,one 0 i (fun _ => rfl)⟩
  · exact ⟨j,one 1 j (fun _ => rfl)⟩
  · exact ⟨k,one 2 k (fun _ => rfl)⟩
  · exact ⟨l,one 3 l (fun _ => rfl)⟩
  · exact ⟨s,one 4 s (fun _ => rfl)⟩

theorem mark (h : Double L) (m : L.length=41) :
    ∃ s i j k l v, Five s i j k l ∧ Marked (L.map (arrange s i j k l)) v := by
  obtain ⟨s,v,w,u⟩ := narrowest h m
  obtain ⟨p,c⟩ := axis9 (restrict_double h s v) w
  obtain ⟨l,ne,kp⟩ := pull s p
  obtain ⟨i,j,k,fr⟩ := fill_frame s l ne
  have d := permute fr h
  refine ⟨s,i,j,k,l,v,fr,d,by rw [List.length_map,m],?_,?_⟩
  · apply home_eq (restrict_double d 4 v)
    · rw [same L (arrange s i j k l) 4 s (fun _ => rfl)]; exact w
    · have r : Keeps (4 : Fin 5) 3 3 := fun _ => rfl
      rw [← Zinc.one_eq _ _ (by decide) r,moved_Y _ fr,Zinc.one_eq _ _ ne kp]
      exact c
  · intro a
    obtain ⟨b,t⟩ := moved_all L s i j k l a
    rw [t,width_move]
    exact u _

end Ternary.Thorn
