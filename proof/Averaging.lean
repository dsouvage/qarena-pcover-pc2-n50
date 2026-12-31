import Std

/-! Integer averaging for a three-column covering-array bound.
    The finite check supplies strict negativity. This file checks the
    contradiction for arbitrary integer Gram representations. -/

namespace Cover50
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {A B I : Type}

def total (L : List A) (f : A → Int) : Int := (L.map f).sum

@[simp] theorem tnil (f : A → Int) : total [] f = 0 := rfl

@[simp] theorem tcons (x : A) (xs : List A) (f : A → Int) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem tmap (L : List A) (f : A → B) (g : B → Int) :
    total (L.map f) g = total L (fun x => g (f x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem tadd (L : List A) (f g : A → Int) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [tcons, ih, tcons, tcons]; omega

theorem tleft (L : List A) (n : Int) (f : A → Int) :
    total L (fun x => n * f x) = n * total L f := by
  induction L with
  | nil => simp
  | cons x xs ih => rw [tcons, tcons, ih, Int.mul_add]

theorem tright (L : List A) (n : Int) (f : A → Int) :
    total L (fun x => f x * n) = total L f * n := by
  simp only [Int.mul_comm _ n, tleft]

theorem tzero (L : List A) : total L (fun _ => 0) = 0 := by
  induction L <;> simp_all

theorem tswap (L : List A) (K : List B) (f : A → B → Int) :
    total L (fun x => total K (f x)) =
    total K (fun y => total L (fun x => f x y)) := by
  induction L with
  | nil => simp [tzero]
  | cons x xs ih =>
    rw [tcons, ih]
    simp only [tcons, tadd]

theorem tcongr {L : List A} {f g : A → Int} (h : ∀ x ∈ L, f x = g x) :
    total L f = total L g := by
  unfold total
  rw [List.map_congr_left h]

theorem tnonneg (L : List A) (f : A → Int) (h : ∀ x, 0 ≤ f x) :
    0 ≤ total L f := by
  induction L with
  | nil => exact Int.le_refl _
  | cons x xs ih => rw [tcons]; exact Int.add_nonneg (h x) ih

theorem tle (L : List A) (f g : A → Int) (h : ∀ x ∈ L, f x ≤ g x) :
    total L f ≤ total L g := by
  induction L with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [tcons, tcons]
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem tconst (L : List A) (v : Int) :
    total L (fun _ => v) = (L.length : Int) * v := by
  induction L with
  | nil => simp
  | cons x xs ih => rw [tcons, ih]; simp [Int.add_mul, Int.add_comm]


def square (L : List I) (f : I → I → Int) : Int :=
  total L (fun i => total L (f i))

def cube (L : List I) (f : I → I → I → Int) : Int :=
  total L (fun i => total L (fun j => total L (f i j)))

theorem squareAdd (L : List I) (f g : I → I → Int) :
    square L (fun i j => f i j + g i j) = square L f + square L g := by
  simp only [square, tadd]

theorem squareScale (L : List I) (n : Int) (f : I → I → Int) :
    square L (fun i j => n * f i j) = n * square L f := by
  simp only [square, tleft]

theorem cubeAdd (L : List I) (f g : I → I → I → Int) :
    cube L (fun i j k => f i j k + g i j k) = cube L f + cube L g := by
  simp only [cube, tadd]

theorem rotate (L : List I) (f : I → I → I → Int) :
    cube L (fun i j k => f j k i) = cube L f := by
  unfold cube
  rw [tswap]
  apply tcongr
  intro i _
  exact tswap L L (fun k j => f i j k)

def gram (R : List A) (v : I → A → Int) (i j : I) : Int :=
  total R (fun r => v i r * v j r)

theorem gram_nonnegative (L : List I) (R : List A) (v : I → A → Int) :
    0 ≤ square L (gram R v) := by
  unfold square gram
  have h (i : I) := tswap L R (fun j r => v i r * v j r)
  simp only [h]
  rw [tswap]
  apply tnonneg
  intro r
  simp only [tleft,tright]
  by_cases e : 0 ≤ total L (fun j => v j r)
  · exact Int.mul_nonneg e e
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

variable [DecidableEq I]

theorem delta (L : List I) (h : L.Nodup) (f : I → Int) (i : I) (m : i ∈ L) :
    total L (fun j => if j = i then f j else 0) = f i := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [tcons]
    by_cases e : x = i
    · subst x
      have hz : total xs (fun j => if j = i then f j else 0) = total xs (fun _ => 0) := by
        apply tcongr
        intro y hy
        have ne : y ≠ i := by intro eq; subst y; exact h.1 hy
        simp [ne]
      simp [hz, tzero]
    · have m' : i ∈ xs := by simpa [List.mem_cons, Ne.symm e] using m
      simp [e,ih h.2 m']

theorem deleteOne (L : List I) (h : L.Nodup) (f : I → Int) (i : I) (m : i ∈ L) :
    total L (fun j => if j = i then 0 else f j) = total L f - f i := by
  have a : total L (fun j => (if j = i then 0 else f j) + (if j = i then f j else 0)) =
      total L f := by
    apply tcongr
    intro y _
    split <;> omega
  rw [tadd,delta L h f i m] at a
  omega

def pairs (L : List I) (f : I → I → Int) : Int :=
  square L (fun i j => if j = i then 0 else f i j)

theorem pairs_eq (L : List I) (h : L.Nodup) (f : I → I → Int) :
    pairs L f = square L f - total L (fun i => f i i) := by
  have e : pairs L f + total L (fun i => f i i) = square L f := by
    unfold pairs square
    rw [← tadd]
    apply tcongr
    intro i hi
    change total L (fun j => if j = i then 0 else f i j) + f i i = total L (f i)
    rw [deleteOne L h (f i) i hi]; omega
  omega

def onTriple (f : I → I → I → Int) (i j k : I) : Int :=
  if j = i ∨ k = i ∨ k = j then 0 else f i j k

def triples (L : List I) (f : I → I → I → Int) : Int := cube L (onTriple f)

theorem cyclic (L : List I) (f : I → I → I → Int) :
    triples L (fun i j k => f j k i) = triples L f := by
  have e : onTriple (fun i j k => f j k i) = (fun i j k => onTriple f j k i) := by
    funext i j k
    unfold onTriple
    split <;> split <;> grind
  unfold triples
  rw [e,rotate]

theorem triplesAdd (L : List I) (f g : I → I → I → Int) :
    triples L (fun i j k => f i j k + g i j k) = triples L f + triples L g := by
  have e : onTriple (fun i j k => f i j k + g i j k) =
      (fun i j k => onTriple f i j k + onTriple g i j k) := by
    funext i j k
    unfold onTriple
    split <;> simp
  unfold triples
  rw [e,cubeAdd]

theorem triplesScale (L : List I) (n : Int) (f : I → I → I → Int) :
    triples L (fun i j k => n * f i j k) = n * triples L f := by
  have e : onTriple (fun i j k => n * f i j k) =
      (fun i j k => n * onTriple f i j k) := by
    funext i j k
    unfold onTriple
    split <;> simp
  unfold triples
  rw [e]
  simp only [cube,tleft]

theorem triplesPair (L : List I) (h : L.Nodup) (size : L.length = 50) (f : I → I → Int) :
    triples L (fun i j _ => f i j) = 48 * pairs L f := by
  unfold triples cube pairs square
  rw [← tleft]
  apply tcongr
  intro i hi
  rw [← tleft]
  apply tcongr
  intro j hj
  by_cases e : j = i
  · have z : onTriple (fun i j _ => f i j) i j = fun _ => 0 := by
      funext k
      simp [onTriple,e]
    rw [z,tzero]; simp [e]
  · have c : onTriple (fun i j _ => f i j) i j =
        fun k => if k = j then 0 else (if k = i then 0 else f i j) := by
      funext k
      unfold onTriple
      split <;> split <;> grind
    rw [c,deleteOne L h (fun k => if k = i then 0 else f i j) j hj,
        deleteOne L h (fun _ => f i j) i hi,tconst,size]
    simp [e]
    omega

-- The local vector of the anchor itself is set to zero.
theorem local_sum (L : List I) (h : L.Nodup) (H : I → I → I → Int)
    (z₁ : ∀ i j, H i i j = 0) (z₂ : ∀ i j, H i j i = 0) :
    triples L H =
      total L (fun i => square L (H i)) - square L (fun i j => H i j j) := by
  have e : onTriple H = (fun i j k => if k = j then 0 else H i j k) := by
    funext i j k
    unfold onTriple
    by_cases a : j = i
    · subst j; simp [z₁]
    by_cases b : k = i
    · subst k; simp [z₂]
    simp [a,b]
  have q (i : I) : pairs L (H i) + total L (fun j => H i j j) = square L (H i) := by
    rw [pairs_eq L h]
    omega
  have s : triples L H + square L (fun i j => H i j j) = total L (fun i => square L (H i)) := by
    unfold triples cube
    rw [e]
    change total L (fun i => pairs L (H i)) + total L (fun i => total L (fun j => H i j j)) = _
    rw [← tadd]
    exact tcongr fun i _ => q i
  omega

def edge (G : I → I → Int) (H : I → I → I → Int) (i j : I) : Int :=
  28224000 * (G i i + G j j) + 2765952000 * G i j + H i j j + H j i i

theorem edge_sum (L : List I) (h : L.Nodup) (size : L.length = 50)
    (G : I → I → Int) (H : I → I → I → Int) (z : ∀ i, H i i i = 0) :
    pairs L (edge G H) = 2765952000 * square L G + 2 * square L (fun i j => H i j j) := by
  have s : square L (fun i j => H j i i) = square L (fun i j => H i j j) :=
    tswap L L (fun i j => H j i i)
  have x : square L (fun i _ => G i i) = 50 * total L (fun i => G i i) := by
    simp [square,tconst,size,tleft]
  have y : square L (fun _ j => G j j) = 50 * total L (fun i => G i i) := by
    simp [square,tconst,size]
  rw [pairs_eq L h]
  unfold edge
  rw [squareAdd,squareAdd,squareAdd,squareScale,squareAdd,x,y,s,squareScale]
  simp only [z,Int.add_zero,tadd,tleft]
  omega

def score (G : I → I → Int) (H : I → I → I → Int) (i j k : I) : Int :=
  (edge G H i j + edge G H j k + edge G H k i) +
    96 * (H i j k + H j k i + H k i j)

theorem rotate_sum (L : List I) (f : I → I → I → Int) :
    triples L (fun i j k => f i j k + f j k i + f k i j) = 3 * triples L f := by
  have a := cyclic L f
  have b := cyclic L (fun i j k => f j k i)
  rw [triplesAdd,triplesAdd]
  omega

theorem accounting (L : List I) (h : L.Nodup) (size : L.length = 50)
    (G : I → I → Int) (H : I → I → I → Int)
    (z₁ : ∀ i j, H i i j = 0) (z₂ : ∀ i j, H i j i = 0) :
    triples L (score G H) =
      144 * (2765952000 * square L G + 2 * total L (fun i => square L (H i))) := by
  have a := rotate_sum L (fun i j _ => edge G H i j)
  have e := edge_sum L h size G H (fun i => z₁ i i)
  have b := triplesPair L h size (edge G H)
  have c := local_sum L h H z₁ z₂
  unfold score
  rw [triplesAdd,triplesScale,rotate_sum L H]
  omega

theorem negative_sum (L : List I) (h : L.Nodup) (size : L.length = 50)
    (f : I → I → I → Int)
    (neg : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, j ≠ i → k ≠ i → k ≠ j → f i j k < 0) :
    triples L f ≤ -117600 := by
  have e : triples L (fun _ _ _ => -1) = -117600 := by
    rw [triplesPair L h size (fun _ _ => -1), pairs_eq L h]
    simp [square,tconst,size]
  rw [← e]
  unfold triples cube
  apply tle
  intro i hi
  apply tle
  intro j hj
  apply tle
  intro k hk
  unfold onTriple
  split
  · omega
  · rename_i ne
    have m := neg i hi j hj k hk (by grind) (by grind) (by grind)
    change f i j k ≤ -1
    omega

/-- A negative score for every triple contradicts the two Gram sums. -/
theorem no_family (L : List I) (h : L.Nodup) (size : L.length = 50)
    (R : List A) (S : List B) (v : I → A → Int) (w : I → I → B → Int)
    (zero : ∀ i x, w i i x = 0)
    (neg : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, j ≠ i → k ≠ i → k ≠ j →
      score (gram R v) (fun t => gram S (w t)) i j k < 0) : False := by
  have z₁ (i j : I) : gram S (w i) i j = 0 := by simp [gram,zero,tzero]
  have z₂ (i j : I) : gram S (w i) j i = 0 := by simp [gram,zero,tzero]
  have a := accounting L h size (gram R v) (fun t => gram S (w t)) z₁ z₂
  have b := negative_sum L h size _ neg
  have c := gram_nonnegative L R v
  have d := tnonneg L (fun i => square L (gram S (w i)))
    (fun i => gram_nonnegative L S (w i))
  omega

#print axioms gram_nonnegative
#print axioms accounting
#print axioms negative_sum
#print axioms no_family
end Cover50
