## Commutative Algebra

<img align="left" src="Media/Headline.svg" width="150">
`Taggar/CommutativeAlgebra` provides tools for computing with ideals in polynomial rings, relying on Gröbner bases. An ideal is defined once using its generators, variables and coefficient settings, and can then be passed directly to other functions. You can test ideal and radical membership and containment, form intersections, quotients and saturations, and compute invariants such as the Krull dimension, Hilbert series and Hilbert polynomial. Computations work over the rationals and over prime fields, with applications in algebraic geometry, geometric theorem proving, combinatorics and polynomial system solving

On Wolfram Paclet Repository: https://resources.wolframcloud.com/PacletRepository/resources/Taggar/SimplicialHomology/

## Installation

Install using the paclet repository:

```mathematica
PacletInstall["Taggar/CommutativeAlgebra"]
(* load in current session *)
<<Taggar`CommutativeAlgebra`
```

## Usage

Define an ideal:

```mathematica
In[]:= ideal = Ideal[{y - x^2, z - x^3}, {x, y, z}]
Out[]= Ideal[{y^2 - x z, x y - z, x^2 - y}, {x, y, z}, <|Modulus->0, CoefficientDomain->Automatic|>]
```

The generators are replaced by a Gröbner basis in the `DegreeReverseLexicographic` order. Retrieve the basis and the variables:

```mathematica
In[]:= {IdealGenerators[ideal], IdealVariables[ideal]}
Out[]= {{y^2 - x z, x y - z, x^2 - y}, {x, y, z}}
```

Define an ideal over a finite field:

```mathematica
In[]:= Ideal[{x^2 + 1}, {x}, Modulus -> 2]
Out[]= Ideal[{1 + x^2}, {x}, <|Modulus->2, CoefficientDomain->Automatic|>]
```

Define an ideal over a field with parameters:

```mathematica
In[]:= Ideal[{a x - 1, x^2 - y}, {x, y}, CoefficientDomain -> RationalFunctions]
Out[]= Ideal[{1 - a^2 y, -1 + a x}, {x, y}, <|Modulus->0, CoefficientDomain->RationalFunctions|>]
```

For a full view of the documentation, see https://resources.wolframcloud.com/PacletRepository/resources/Taggar/SimplicialHomology/.

## Version log

**Version 1.0.0,** *on 24 December, 2026* &mdash; First release. [log](https://github.com/zplus11/CommutativeAlgebra/compare/v0.0.1...v1.0.0)

**v0.0.1,** *on 23 December, 2026* &mdash; Initial upload with some documentation.

## License

Licensed under MIT. See [LICENSE](LICENSE).