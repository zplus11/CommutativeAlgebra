## Commutative Algebra

`Taggar/CommutativeAlgebra` is a Wolfram Language paclet that provides support for working with polynomial ideals in WL.

## Installation

Clone the repository, and add the root to paclet directories:

```mathematica
PacletDirectoryLoad["path/to/root"];
(* load the library *)
<<Taggar`CommutativeAlgebra`
```

## Usage

Define an ideal:

```mathematica
In[]:= ideal = Ideal[{y - x^2, z - x^3}, {x, y, z}]
Out[]= Ideal[{y^2 - x z, x y - z, x^2 - y}, {x, y, z}, <|Modulus->0, CoefficientDomain->Automatic|>]
```

Inputs are normalised according to DegreeReverseLexicographic Grobner basis generators. Define an ideal over a finite or a parametric field:

```mathematica
In[]:= Ideal[{a x - 1, x^2 - y}, {x, y}, CoefficientDomain -> RationalFunctions]
Out[]= Ideal[{1 - a^2 y, -1 + a x}, {x, y}, <|Modulus->0, CoefficientDomain->RationalFunctions|>]
```

WIP.

## Version log

**Version 0.0.1,** *on 23 December, 2026* &mdash; Initial release with some documentation.

## License

Licensed under MIT. See [LICENSE](LICENSE).