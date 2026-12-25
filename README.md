# ShadeWalk.sg

Online build of the ShadeWalk.sg web tool (shade-aware pedestrian routing for Singapore):
**https://shawnzhang7829.github.io/ShadeWalk.sg/**

This repository holds only the published site. The page script is `app.*.js`; the data in `data/` are
loaded on demand (network and routing data first, hourly shade, flow fields, 3D buildings / trees and raster
frames when they are needed).

Code, methods and data sources: https://github.com/Shawnzhang7829/ShadeWalk

## Data use

The data files and map tiles in this repository are published only so that the ShadeWalk.sg web tool can be viewed in a
browser. They have **not** been released as open data. Until the author releases them officially, automated or bulk
downloading, scraping, mirroring, redistribution and use for training AI models are not permitted (see `LICENSE`).
The tree layers shown online are generalised for display (positions offset, heights in classes).
